#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Normalize the frozen scalar FP rounding body with its exact control effects."""
from argparse import ArgumentParser
import re

from gen_reg_data import HEADER, STD
from gen_scalar_fp_unpack import ALT_SOURCE, MODEL

from module_header import module_source as lean_module_source

SITES = {
    "bitvector_at": lambda n: f"(Undef.bits {n})",
    "real_at": lambda _: "(Undef.real : Undef real)",
    "bool_at": lambda _: "Undef.bool",
}


def promote(body):
    alt = r"\s+".join(map(re.escape, ALT_SOURCE.replace("SailM Bool", "SailME (BitVec N) Bool").split()))
    body, count = re.subn(alt, "(Early.lift Effects.alternateFP)", body)
    assert count == 1

    begin = body.index("      let w__3 ← (( do (UsingAArch32 ())")
    end = body.index("      ((Sail.BitVec.castWidth ) <$> (FPZero sign N))", begin)
    body = body[:begin] + "      Early.lift (Effects.markTinyRound fpexc)\n" + body[end:]
    body, count = re.subn(
        r"let w__10 ← \(\( do readReg FPSR \) : SailME \(BitVec N\) \(BitVec 64\) \)\s*"
        r"writeReg FPSR \(Sail.BitVec.updateSubrange w__10 3 3 1#1\)",
        "(Early.lift Effects.markUnderflow)", body)
    assert count == 1
    body = body.replace("(FPProcessException ", "(Early.lift (Effects.signal ")
    body = re.sub(r"(\(Early\.lift \(Effects\.signal FPExc_\w+ fpcr)\)", r"\1))", body)
    body = body.replace("(InStreamingMode ())", "(Early.lift (Effects.ask .streaming))")
    body = body.replace("(IsFullA64Enabled ())", "(Early.lift (Effects.ask .fullA64))")
    body = body.replace("SailME.throw", "Early.exit")
    body = body.replace("(FPZero sign N)", "(pure (zero fmt sign) : Early (BitVec N) (BitVec N))")
    body = body.replace("(FPInfinity sign N)", "(pure (infinity fmt sign) : Early (BitVec N) (BitVec N))")
    body = body.replace("(FPMaxNormal sign N)", "(pure (maxNormal fmt sign) : Early (BitVec N) (BitVec N))")

    for kind, generator in SITES.items():
        def sample(match):
            site, argument = match.groups()
            choice = generator(argument)
            return f"(Early.lift (Effects.sample {site} {choice} (undef_pure {choice} trivial)))"
        if kind == "bitvector_at":
            body = re.sub(
                r"\(undefined_bitvector_at \(← occLabel (\d+)\)\s+([^)]*\(N\)\)|\d+)\)",
                sample, body)
        else:
            body, count = re.subn(rf"\(undefined_{kind} \(← occLabel (\d+)\) (\(\))\)", sample, body)
            assert count > 0, kind
    body = re.sub(r"SailME\s+\(BitVec N\)", "Early (BitVec N)", body)
    forbidden = r"\b(?:SailME|HaveAltFP|UsingAArch32|FPProcessException|occLabel|readReg|writeReg|ArmFull\.assert)\b"
    assert not re.search(forbidden, body), sorted(set(re.findall(forbidden, body)))
    return body


def native_source(body):
    body = re.sub(r"Early\.lift (Effects\.\w+)(?!\w)", r"Early.lift (\1)", body)
    chunks = []
    while (begin := body.find("Early.lift (")) >= 0:
        chunks.append(body[:begin])
        start = begin + len("Early.lift ")
        depth = 1
        end = start + 1
        while depth:
            depth += (body[end] == "(") - (body[end] == ")")
            end += 1
        chunks.append("liftM (" + body[start:end] + ".sail)")
        body = body[end:]
    chunks.append(body)
    return "".join(chunks).replace("Early.exit", "SailME.throw").replace("Early (BitVec", "SailME (BitVec")


def round_shape(format):
    return f"""private theorem round_sail_{format} (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠ .FPRounding_TIEAWAY) :
    (round .{format} op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc Format.{format}.bits := by
  rw [round, Early.sail_close, round_early_sail, FPRoundBase__1]
  apply congrArg SailME.run
  unfold roundTrace
  simp only [Effects.sail_alternateFP, alternative_rounding_lift,
    Effects.sail_markTinyRound, tiny_round_lift]
  have valid := roundingModeValid rounding allowed
  simp only [magnitudeProjection, signProjection, pairEta]
  rw [left_model Format.{format}.bits op input]
  simp only [pure_bind, right_model Format.{format}.bits op input]
  generalize input.right 0 = normalized
  simp (config := {{decide := true}}) only [Effects.sail_sample, Effects.sail_signal, Effects.sail_ask, Effects.sail_alternateFP,
      Effects.sail_markUnderflow, ControlQuery.model,
      ufcModel, Undef.run,
      fpZero_model .half, fpZero_model .single, fpZero_model .double,
      fpInfinity_model .half, fpInfinity_model .single, fpInfinity_model .double,
      fpMaxNormal_model .half, fpMaxNormal_model .single, fpMaxNormal_model .double,
      Format.bits, Format.exponentBits, Format.fractionBits, Format.minimumExponent,
      ArmFull.assert, PreSail.assert, input.testNonzero, valid,
      magnitudeProjection, signProjection, pairEta,
      liftM_pure, liftM_bind, liftM_map, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  iterate 10 (apply trace_bind_congr; intro)
  apply trace_if_congr
  · intro _
    apply trace_bind_congr
    intro a32
    cases a32 <;> cases fpexc <;> rfl
  · intro _
    apply trace_bind_congr
    intro trapped
    apply trace_if_congr
    · intro _
      rfl
    · intro _
      rfl

"""


def generate():
    source = (MODEL / "M0881.lean").read_text().split("def FPRoundBase__1 ", 1)[1]
    _, body = source.split(" := SailME.run do\n", 1)
    body = body.split("\n\n\n", 1)[0]
    body, count = re.subn(r"^ +ArmFull\.assert[^\n]*\n", "", body, flags=re.M)
    assert count == 5
    a = body.index("  let minimum_exp ←")
    b = body.index("  let sign ←", a)
    body = body[:a] + """  let _ ← (Early.lift (Effects.sample 892 Undef.int (undef_pure Undef.int trivial)) : Early (BitVec N) Int)
  let E : Int := fmt.exponentBits
  let F : Int := fmt.fractionBits
  let minimum_exp : Int := fmt.minimumExponent
""" + body[b:]
    a = body.index("  let (mantissa, sign) :")
    b = body.index("  let altfp ←", a)
    body = body[:a] + """  let sign : BitVec 1 := if lt_real op (0) then 1#1 else 0#1
  let (exponent, mantissa) := input.right 0
""" + body[b:]
    body = promote(body)
    native = native_source(body)
    return f"""{HEADER}
import IsaWitness.Std.Forms.ScalarFP.Early
import IsaWitness.Std.Forms.ScalarFP.RoundInput

/-! Exact scalar rounding body. Generated by tools/gen_scalar_fp_round.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPExc FPRounding
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

variable {{real : Type}} [SailReal real] [SailReal.Laws real]

def Format.minimumExponent : Format → Int
  | .half => -14
  | .single => -126
  | .double => -1022

noncomputable def roundEarly (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : Early (BitVec fmt.bits) (BitVec fmt.bits) := do
  let N := fmt.bits
{body}

noncomputable def round (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : Effects (BitVec fmt.bits) :=
  Early.close (roundEarly fmt op input fpcr rounding fpexc)

private noncomputable def roundTrace (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) : SailME (BitVec fmt.bits) (BitVec fmt.bits) := do
  let N := fmt.bits
{native}

private theorem round_early_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) :
    (roundEarly fmt op input fpcr rounding fpexc).sail = roundTrace fmt op input fpcr rounding fpexc := by
  unfold roundEarly roundTrace
  simp only [Early.sail_bind, Early.sail_if, Early.sail_pure, Early.sail_map,
    Early.sail_lift, Early.sail_exit]
  rfl

private theorem fpZero_model (fmt : Format) (sign : BitVec 1) :
    FPZero sign fmt.bits = pure (zero fmt sign) :=
  funext (zero_run fmt sign)

private theorem fpInfinity_model (fmt : Format) (sign : BitVec 1) :
    FPInfinity sign fmt.bits = pure (infinity fmt sign) :=
  funext (infinity_run fmt sign)

private theorem fpMaxNormal_model (fmt : Format) (sign : BitVec 1) :
    FPMaxNormal sign fmt.bits = pure (maxNormal fmt sign) :=
  funext (maxNormal_run fmt sign)

private theorem roundingModeValid (mode : FPRounding) (h : mode ≠ .FPRounding_TIEAWAY) :
    bne mode .FPRounding_TIEAWAY = true := by
  cases mode <;> first | rfl | exact False.elim (h rfl)

private theorem alternative_rounding_lift {{result : Type}} (ah : Bool) :
    (do
      let alternate ← liftM Effects.alternateModel
      pure (alternate && ah) : SailME result Bool) =
    (do
      let alternate ← liftM (HaveAltFP ())
      if alternate then
        let a32 ← liftM (UsingAArch32 ())
        pure (!a32 && ah)
      else pure false : SailME result Bool) := by
  simp only [Effects.alternateModel, liftM_bind, bind_assoc]
  congr 1
  funext alternate
  cases alternate <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    liftM_pure, liftM_bind, pure_bind, bind_assoc, Bool.false_and]

private theorem tiny_round_lift {{result value : Type}} (fpexc : Bool)
    (rest : SailME result value) :
    (do liftM (tinyRoundModel fpexc); rest) =
    (do
      let a32 ← liftM (UsingAArch32 ())
      if a32 then
        let fpscr ← liftM (FPSCR_read__1 ())
        liftM (FPSCR_write (_update_FPSCR_Type_UFC fpscr 1#1))
        rest
      else
        if fpexc then
          let fpsr ← liftM (readReg Register.FPSR)
          liftM (writeReg Register.FPSR (Sail.BitVec.updateSubrange fpsr 3 3 1#1))
        rest) := by
  simp only [tinyRoundModel, liftM_bind, bind_assoc]
  congr 1
  funext a32
  cases a32 <;> cases fpexc <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      ufcModel, liftM_bind, liftM_pure, pure_bind, bind_assoc]

private theorem trace_bind_congr {{result α β : Type}} (m : SailME result α)
    {{k l : α → SailME result β}} (same : ∀ a, k a = l a) :
    (m >>= k) = (m >>= l) := congrArg (m >>= ·) (funext same)

private theorem trace_if_congr {{α : Type}} {{p : Prop}} [Decidable p]
    {{a b c d : α}} (yes : p → a = c) (no : ¬ p → b = d) :
    (if p then a else b) = (if p then c else d) := by
  by_cases choice : p
  · simpa only [ite_eq_left choice] using yes choice
  · simpa only [ite_eq_right choice] using no choice

private theorem magnitudeProjection (op : real) :
    (if lt_real op 0 then (neg_real op, (1#1 : BitVec 1)) else (op, 0#1)).1 =
      SailReal.abs op := by
  change _ = (if lt_real op 0 then neg_real op else op)
  split <;> rfl

private theorem signProjection (op : real) :
    (if lt_real op 0 then (neg_real op, (1#1 : BitVec 1)) else (op, 0#1)).2 =
      (if lt_real op 0 then 1#1 else 0#1) := by
  split <;> rfl

private theorem left_model (width : Nat) (op : real) (input : RoundInput op) :
    sailWhileFuelM (m := SailME (BitVec width)) 1048576
        (fun x => pure (lt_real x.2 1)) (0, SailReal.abs op)
        (fun x => pure (x.1 - 1, mult_real x.2 2)) =
      pure (input.left 0) :=
  input.model_left 0

private theorem pairEta {{a b : Type}} (p : a × b) : (p.1, p.2) = p := by
  cases p
  rfl

private theorem right_model (width : Nat) (op : real) (input : RoundInput op) :
    sailWhileFuelM (m := SailME (BitVec width)) 1048576
        (fun x => pure (gteq_real x.2 2)) (input.left 0)
        (fun x => pure (x.1 + 1, div_real x.2 2)) =
      pure (input.right 0) :=
  input.model_right 0

{round_shape("half")}
{round_shape("single")}
{round_shape("double")}
theorem round_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (rounding : FPRounding) (fpexc : Bool) (allowed : rounding ≠ .FPRounding_TIEAWAY) :
    (round fmt op input fpcr rounding fpexc).sail =
      FPRoundBase__1 op fpcr rounding false fpexc fmt.bits := by
  cases fmt
  · exact round_sail_half op input fpcr rounding fpexc allowed
  · exact round_sail_single op input fpcr rounding fpexc allowed
  · exact round_sail_double op input fpcr rounding fpexc allowed

theorem rounding_model (fpcr : BitVec 64) :
    FPRoundingMode fpcr = pure (ScalarFP.rounding fpcr) :=
  funext (rounding_run fpcr)

theorem rounding_allowed (fpcr : BitVec 64) :
    ScalarFP.rounding fpcr ≠ .FPRounding_TIEAWAY := by
  unfold ScalarFP.rounding
  split <;> intro impossible <;> cases impossible

theorem round_explicit_mode_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (mode : FPRounding) (fpexc : Bool) (allowed : mode ≠ .FPRounding_TIEAWAY) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) mode fpexc).sail =
      FPRound__2 op fpcr mode fpexc fmt.bits := by
  rw [round_sail _ _ _ _ _ _ allowed]
  simp only [FPRound__2, map_eq_pure_bind, Sail.BitVec.castWidth_eq, bind_pure]

theorem round_mode_sail (fmt : Format) (op : real) (input : RoundInput op)
    (fpcr : BitVec 64) (fpexc : Bool) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (ScalarFP.rounding fpcr) fpexc).sail =
      FPRound__2 op fpcr (ScalarFP.rounding fpcr) fpexc fmt.bits :=
  round_explicit_mode_sail fmt op input fpcr (ScalarFP.rounding fpcr) fpexc (rounding_allowed fpcr)

theorem round_default_mode_sail (fmt : Format) (op : real) (input : RoundInput op) (fpcr : BitVec 64) :
    (round fmt op input (Sail.BitVec.updateSubrange fpcr 26 26 0#1) (ScalarFP.rounding fpcr) true).sail =
      FPRound op fpcr fmt.bits := by
  rw [round_mode_sail]
  simp only [FPRound, FPRound__1, rounding_model, map_eq_pure_bind, Sail.BitVec.castWidth_eq,
    pure_bind, bind_pure]

#print axioms round_sail
#print axioms round_default_mode_sail

end IsaWitness.Std.Forms.ScalarFP
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/ScalarFP/Round.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
