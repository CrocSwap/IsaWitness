#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Translate scalar NaN and denormal handling and preserve the frozen choices."""
from argparse import ArgumentParser
import re

from gen_reg_data import HEADER, STD
from gen_scalar_fp_unpack import ALT_SOURCE, MODEL

from module_header import module_renderer

lean_module_source = module_renderer(
    "fpTypePure", "kind_eq",
    helper_scope="Special", scoped_helpers=('fpTypePure',),
)

ALT_PATTERN = r"\s+".join(map(re.escape, ALT_SOURCE.split()))
ALT_PATTERN = ALT_PATTERN.replace("w__1", r"(?P<query>w__\d+)", 1).replace("w__1", "(?P=query)", 1)


def body_of(module, name):
    source = (MODEL / f"{module}.lean").read_text()
    return source.split(f"def {name} ", 1)[1].split(" := do\n", 1)[1].split("\n\n\n", 1)[0]


def promote(body):
    body = re.sub(ALT_PATTERN, "Effects.alternateFP", body)
    body = re.sub(r"^ +ArmFull\.assert .*?(?:\n\s+result\) == 64\)\)\))? \"[^\"]+\"\n",
                  "", body, flags=re.M | re.S)
    body = body.replace("(BitVec k_N)", "(BitVec fmt.bits)")
    body = re.sub(r":\s+SailM\b", ": Effects", body)
    body = re.sub(r"\(Sail.BitVec.length (op[23]|result)\)", "fmt.bits", body)
    body = body.replace("FPProcessException ", "Effects.signal ")
    body = body.replace("FPDefaultNaN__1 fpcr fmt.bits", "defaultNaN fmt fpcr")
    body = re.sub(r"\(undefined_bool_at \(← occLabel (\d+)\) \(\)\)",
                  r"(Effects.sample \1 Undef.bool (undef_pure Undef.bool trivial))", body)
    body = re.sub(r"\(undefined_bitvector_at \(← occLabel (\d+)\)\s+(fmt.bits|\d+)\)",
                  r"(Effects.sample \1 (Undef.bits \2) (undef_pure (Undef.bits \2) trivial))", body)
    body = re.sub(r"\(undefined_FPType \(← occLabel (\d+)\) \(\)\)",
                  r"(Effects.sample \1 (Undef.model .«FPType») fpTypePure)", body)
    unsupported = re.findall(r"^.*\b(?:SailM|HaveAltFP|UsingAArch32|occLabel|FPDefaultNaN__1|ArmFull.assert)\b.*$", body, re.M)
    assert not unsupported, unsupported
    return body


def promote_nan(body):
    body = promote(body)
    body = re.sub(r"\(FPProcessNaN__1 (type_nan|type\d) (op\d) fpcr fpexc\)",
                  lambda m: f"(processNaN fmt {m[2]} fpcr fpexc {m[1]} (by\n"
                            "                        first | exact type_nan_valid | exact Or.inl rfl"
                            " | exact Or.inr rfl))", body)
    body = re.sub(r"if \(\(BEq.beq (type\d) (FPType_[SQ]NaN)\) : Bool\)",
                  r"if h : (\1 == \2) = true", body)
    body = body.replace("exact Or.inl rfl | exact Or.inr rfl", "exact Or.inl (kind_eq h) | exact Or.inr (kind_eq h)")
    return body


def definitions():
    two = promote_nan(body_of("M0956", "FPProcessNaNs__1"))
    three = promote_nan(body_of("M0956", "FPProcessNaNs3__1"))
    two = two.replace("  if (((altfp && op1_nan) && op2_nan) : Bool)",
                      """  have type_nan_valid : IsNaN type_nan := by
    dsimp [type_nan]
    split <;> simp only [IsNaN, true_or, or_true]
  if (((altfp && op1_nan) && op2_nan) : Bool)""", 1)
    three = three.replace("fpTypePure) ) : Effects FPType",
                          "fpTypePure) ) : Effects ModelGen.«FPType».ty")
    # The alternate-mode value of the type has to be established using the
    # guard. The arbitrary original draw is retained but unused on this path.
    three = three.replace("  let type_nan : FPType :=", "  let chosen_nan : FPType :=").replace(
        "    if (altfp : Bool)\n    then\n      (if ", "    (if ", 1).replace(
        "      else FPType_QNaN)\n    else type_nan", "      else FPType_QNaN)", 1)
    three = re.sub(r"(processNaN fmt op\d fpcr fpexc) type_nan", r"\1 chosen_nan", three)
    three = three.replace("  let done ←", """  have type_nan_valid : IsNaN chosen_nan := by
    dsimp [chosen_nan]
    split <;> simp only [IsNaN, true_or, or_true]
  let done ←""", 1)
    denorms2 = promote(body_of("M0882", "FPProcessDenorms")).replace("(N != 16)", "(fmt.bits != 16)")
    denorms3 = promote(body_of("M0882", "FPProcessDenorms3")).replace("(N != 16)", "(fmt.bits != 16)")
    return f"""
noncomputable def processNaNs (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    Effects (Bool × BitVec fmt.bits) := do
{two}

noncomputable def processNaNs3 (fmt : Format) (type1 type2 type3 : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    Effects (Bool × BitVec fmt.bits) := do
{three}

noncomputable def processDenorms (fmt : Format) (type1 type2 : FPType) (fpcr : BitVec 64) :
    Effects Unit := do
{denorms2}

noncomputable def processDenorms3 (fmt : Format) (type1 type2 type3 : FPType) (fpcr : BitVec 64) :
    Effects Unit := do
{denorms3}
"""


def generate():
    return f"""{HEADER}
import IsaWitness.Std.Forms.ScalarFP.Primitives
import IsaWitness.Std.Forms.ScalarFP.ResultRefinement

/-! Scalar NaN and denormal handling. Generated by tools/gen_scalar_fp_special.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPExc FPType
set_option autoImplicit false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.ScalarFP

abbrev IsNaN (kind : FPType) : Prop := kind = .FPType_SNaN ∨ kind = .FPType_QNaN

private theorem kind_eq {{kind expected : FPType}} (h : (kind == expected) = true) :
    kind = expected := by
  cases kind <;> cases expected <;> first | rfl | cases h

private theorem fpTypePure : (Undef.model .«FPType»).Pure := by
  intro label s
  exact ⟨_, rfl⟩

noncomputable def processNaN (fmt : Format) (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) (kind : FPType) (_valid : IsNaN kind) : Effects (BitVec fmt.bits) := do
  let result ← if kind == .FPType_SNaN then do
    if fpexc then Effects.signal .FPExc_InvalidOp fpcr
    pure (BitVec.update op (fmt.fractionBits - 1).toNat (Bit 1#1))
  else pure op
  if _get_FPCRType_DN fpcr == 1#1 then defaultNaN fmt fpcr else pure result

private theorem pure_sail {{α : Type}} (x : α) :
    (pure x : Effects α).sail = (pure x : SailM α) := rfl

theorem processNaN_sail (fmt : Format) (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) (kind : FPType) (valid : IsNaN kind) :
    (processNaN fmt op fpcr fpexc kind valid).sail = FPProcessNaN__1 kind op fpcr fpexc := by
  rcases valid with h | h <;> subst kind <;> cases fmt <;>
    cases fpexc <;> cases dn : _get_FPCRType_DN fpcr == 1#1 <;>
    simp (config := {{decide := true}}) only [processNaN, FPProcessNaN__1,
      Format.bits, Format.fractionBits, Format.exponentBits, Sail.BitVec.length, ArmFull.assert, PreSail.assert,
      Effects.sail_bind_effect, pure_sail, Effects.sail_if, Effects.sail_signal,
      defaultNaN_sail, dn, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure_bind, bind_assoc, bind_pure, map_eq_pure_bind, Sail.BitVec.castWidth_eq] <;> rfl
{definitions()}

private theorem sail_dif {{α : Type}} (p : Prop) [Decidable p]
    (yes : p → Effects α) (no : ¬ p → Effects α) :
    (if h : p then yes h else no h).sail = if h : p then (yes h).sail else (no h).sail := by
  split <;> simp_all only [dif_pos, dif_neg]

private theorem alternateFlag (ah : Bool) :
    (do
      let alternate ← Effects.alternateModel
      pure (alternate && ah) : SailM Bool) =
    (do
      let alternate ← HaveAltFP ()
      if alternate then
        let a32 ← UsingAArch32 ()
        pure (!a32 && ah)
      else pure false : SailM Bool) := by
  simp only [Effects.alternateModel, bind_assoc]
  congr 1
  funext alternate
  cases alternate <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    pure_bind, bind_assoc, Bool.false_and]

theorem processDenorms_sail (fmt : Format) (type1 type2 : FPType) (fpcr : BitVec 64) :
    (processDenorms fmt type1 type2 fpcr).sail = FPProcessDenorms type1 type2 fmt.bits fpcr := by
  cases fmt <;> simp only [processDenorms, FPProcessDenorms, Effects.sail_bind_effect,
    Effects.sail_alternateFP, alternateFlag, Effects.sail_if, Effects.sail_signal,
    pure_sail, pure_bind, bind_assoc, Format.bits, Bool.false_and] <;> rfl

theorem processDenorms3_sail (fmt : Format) (type1 type2 type3 : FPType) (fpcr : BitVec 64) :
    (processDenorms3 fmt type1 type2 type3 fpcr).sail = FPProcessDenorms3 type1 type2 type3 fmt.bits fpcr := by
  cases fmt <;> simp only [processDenorms3, FPProcessDenorms3, Effects.sail_bind_effect,
    Effects.sail_alternateFP, alternateFlag, Effects.sail_if, Effects.sail_signal,
    pure_sail, pure_bind, bind_assoc, Format.bits, Bool.false_and] <;> rfl

private theorem bind_congr_right {{α β : Type}} (m : SailM α)
    {{k l : α → SailM β}} (same : ∀ x, k x = l x) :
    (m >>= k) = (m >>= l) := congrArg (m >>= ·) (funext same)

theorem processNaNs_sail (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs fmt type1 type2 op1 op2 fpcr fpexc).sail =
      FPProcessNaNs__1 type1 type2 op1 op2 fpcr fpexc := by
  cases fmt <;>
    simp (config := {{decide := true}}) only [processNaNs, FPProcessNaNs__1, processNaN_sail .half,
      processNaN_sail .single, processNaN_sail .double,
      Effects.sail_bind_effect, Effects.sail_alternateFP, alternateFlag,
      Effects.sail_sample, Effects.sail_if, Effects.sail_map_effect, sail_dif, pure_sail,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      dite_eq_ite, map_eq_pure_bind, pure_bind, bind_assoc, bind_pure, Bool.false_and] <;>
    iterate 6 (apply bind_congr_right; intro) <;>
    (split <;> rename_i hphase <;> try simp only [hphase, ↓reduceIte]) <;>
    repeat' (first | rfl | (split <;> rename_i hguard <;>
      try simp only [hguard, dif_pos, dif_neg, ↓reduceIte, processNaN_sail]))

private theorem testNoNaN (kind : FPType)
    (signaling : (kind == FPType_SNaN) ≠ true) (quiet : (kind == FPType_QNaN) ≠ true) :
    ¬ IsNaN kind := by
  rintro (rfl | rfl)
  · exact signaling rfl
  · exact quiet rfl

private theorem then_returns {{α β : Type}} (m : Effects α) (k : α → Effects β)
    {{p : β → Prop}} (next : ∀ x, (k x).Returns p) : (m >>= k).Returns p :=
  Effects.returns_bind (Effects.returns_all m) (fun x _ => next x)

theorem processNaNs_returns (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs fmt type1 type2 op1 op2 fpcr fpexc).Returns
      (fun p => p.1 = false → ¬ IsNaN type1 ∧ ¬ IsNaN type2) := by
  unfold processNaNs
  iterate 3 (apply then_returns; intro)
  dsimp only
  repeat' first
    | (apply then_returns; intro)
    | split
  all_goals
    first
    | exact fun h => Bool.noConfusion h
    | exact fun _ => ⟨testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption)⟩

theorem processNaNs3_returns (fmt : Format) (type1 type2 type3 : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs3 fmt type1 type2 type3 op1 op2 op3 fpcr fpexc).Returns
      (fun p => p.1 = false → ¬ IsNaN type1 ∧ ¬ IsNaN type2 ∧ ¬ IsNaN type3) := by
  unfold processNaNs3
  iterate 4 (apply then_returns; intro)
  repeat' first
    | (apply then_returns; intro)
    | split
  all_goals
    first
    | exact fun h => Bool.noConfusion h
    | exact fun _ => ⟨testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption)⟩

private theorem sail_fpType_sample (site : Nat) (recorded : site ∈ arithmeticChoiceSites) :
    (Effects.sample site (Undef.model .«FPType») fpTypePure recorded).sail =
      (do let label ← occLabel site; undefined_FPType label ()) :=
  Effects.sail_sample site (Undef.model .«FPType») fpTypePure recorded

theorem processNaNs3_sail (fmt : Format) (type1 type2 type3 : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs3 fmt type1 type2 type3 op1 op2 op3 fpcr fpexc).sail =
      FPProcessNaNs3__1 type1 type2 type3 op1 op2 op3 fpcr fpexc := by
  cases fmt <;>
    simp (config := {{decide := true}}) only [processNaNs3, FPProcessNaNs3__1, processNaN_sail .half,
      processNaN_sail .single, processNaN_sail .double,
      Effects.sail_bind_effect, Effects.sail_alternateFP, alternateFlag,
      sail_fpType_sample, Effects.sail_sample, Effects.sail_if, Effects.sail_map_effect, sail_dif, pure_sail,
      Undef.run, ModelGen.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      dite_eq_ite, map_eq_pure_bind, pure_bind, bind_assoc, bind_pure, Bool.false_and] <;>
    (apply bind_congr_right (occLabel 1025); intro initialLabel
     apply bind_congr_right (undefined_bitvector_at initialLabel _); intro initialized
     apply bind_congr_right (HaveAltFP ()); intro supports
     apply bind_congr_right; intro alternate
     try rw [sail_fpType_sample]
     dsimp only [ModelGen.ty]
     rw [bind_assoc]
     iterate 4 (apply bind_congr_right; intro)
     cases alternate) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | (split <;> rename_i hguard <;>
      try simp only [hguard, dif_pos, dif_neg, ↓reduceIte, processNaN_sail]))

#print axioms processNaNs3_sail
#print axioms processNaNs_returns
#print axioms processNaNs3_returns
#print axioms processNaN_sail
#print axioms processNaNs_sail
#print axioms processDenorms_sail
#print axioms processDenorms3_sail

end IsaWitness.Std.Forms.ScalarFP
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/ScalarFP/Special.lean"
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert path.read_text() == source
    else:
        path.write_text(source)


if __name__ == "__main__":
    main()
