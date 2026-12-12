#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar and vector SIMD fixed-point SCVTF and UCVTF witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from gen_simd_fmov_immediate import exclude_reserved
from simd_route_binding import adapter, catalog_arms

from module_header import module_renderer

lean_module_source = module_renderer(
    "accepted", "body", "body_reads", "byFormat", "case_effects", "converted", "dst",
    "encode_inj", "encode_mask", "encode_onto", "fraction", "immediate", "reject", "selection",
    "src",
)

OUTPUT = STD / "Forms/ScalarFP/SimdScaledFromFixedForms.lean"


def emit(name, vector, unsigned):
    shape = "simd" if vector else "sisd"
    root = "Ucvtf" if unsigned else "Scvtf"
    form = f"{root.lower()}_advsimd_fix_aarch64_instrs_vector_shift_conv_int_{shape}"
    earlier_value = f"0x{(0x0F00E400 | (int(unsigned) << 29)):08X}#32"
    reserved = f"[(0xBFF8FC00#32, {earlier_value})]" if vector else "[]"
    mask, value, see = inventory(form, reserved=reserved)
    fields = (Field("immh", 19, 4), Field("immb", 16, 3), Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (16, 3, "immb"), (19, 4, "immh"), (29, 1, None))
    if vector:
        fields = (Field("q", 30, 1),) + fields
        args += ((30, 1, "q"),)
    call = " ".join("x." + field if field else f"{int(unsigned)}#1" for _, _, field in args)
    order = ", ".join(f.name for f in fields)
    wide = "(x.q == 1#1)" if vector else "false"
    vec = "true" if vector else "false"
    sign = "true" if unsigned else "false"
    splitq = "  rcases AddSubImm.bit1_cases q with rfl | rfl\n" if vector else ""
    cases = " | ".join("rfl" for _ in range(16))
    decoder = "decode_" + form
    encoded = encoding(form, mask, value, fields)
    excluded, reject_proof = None, ""
    if vector:
        encoded = exclude_reserved(fields, encoded, value=earlier_value)
        earlier = ((83, "earlierMovi"), (84, "earlierMvni")) if unsigned else ((83, "earlierMovi"),)
        for index, label in earlier:
            guard = next(guard for see, guard, _ in catalog_arms()[0] if see == index)
            encoded += f"\nprivate def {label} : Guard := {guard}\n"
        labels = ", ".join(label for _, label in earlier)
        excluded = f"[{labels}]"
        split = """    rcases List.mem_cons.mp present with rfl | other
    all_goals try
      have only := List.mem_singleton.mp other
      subst guard
""" if unsigned else """    simp only [List.mem_singleton] at present
    subst guard
"""
        reject_proof = f"""  have rejected : Rejects (encode x) {excluded} := by
    intro guard present
{split}    all_goals
      apply Bool.eq_false_iff.mpr
      intro matchWord
      simp only [{labels}, Guard.test, Bool.and_eq_true, beq_iff_eq] at matchWord
      apply x.property
      change encode x &&& 0xBFF8FC00#32 = {earlier_value}
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have field (j : Nat) := congrArg (fun w => BitVec.getLsbD w j) matchWord.2.1
      have base := congrArg (fun w : BitVec 32 => w.getLsbD i) pinned
      simp only [BitVec.getLsbD_extractLsb'] at field
      simp only [BitVec.getLsbD_and] at base ⊢
      iterate 19 (rcases i with _ | i; · simp at base ⊢ <;> assumption)
      iterate 4
        rcases i with _ | i
        · first | simpa using field 0 | simpa using field 1 | simpa using field 2 | simpa using field 3
      iterate 9 (rcases i with _ | i; · simp at base ⊢ <;> assumption)
      omega
"""
    onto = "encode_onto" if vector else "(fun w h _ => encode_onto w h)"
    destruct = f"⟨⟨{order}⟩, allowed⟩" if vector else f"⟨{order}⟩"
    projections = ", Fields.q, Fields.immh, Fields.immb, Fields.rn, Fields.rd" if vector else ""
    return f"""namespace {name}

{encoded}
{adapter(form, args, fields=fields, real_decoder=True, reserved=reserved, excluded=excluded, reject_proof=reject_proof)}
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x =>
    converted real bti {vec} {wide} {sign} (dst x) (src x) x.immh x.immb) .done).prog real x

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads ScalarFP.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact converted_reads real bti {vec} {wide} {sign} (dst x) (src x) x.immh x.immb
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads ScalarFP.reads)

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) {call} s = (body real bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [body, Case.ofLawful_prog]
  rcases x with {destruct}
{splitq}  all_goals rcases highCases immh with {cases}
  all_goals
    simp (config := {{decide := true}}) only [converted, selection, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
      Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte{projections}]
  all_goals
    try (cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ _ hb cfg] | rw [reject_run _ _ hb cfg] | skip
  all_goals
    unfold {decoder}
    simp (config := {{decide := true}}) only [SimdFromFixed.model, decodedFraction, SimdToFixed.Geometry.lanes,
      fpcr_read_run, ScalarFP.rounding_run, Format.bits, IsaWitness.Std.Forms.VectorLogical.dataSize, src, dst, nat, HaveFP16Ext, feature_run,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind,
      pure, EStateM.pure, Prog.run_raise{projections}]
  all_goals
    try simp only [hp, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals
    try simp only [EStateM.bind, fpcr_read_run, ScalarFP.rounding_run]
  all_goals first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

noncomputable def spec : FormSpec form :=
  {{ Sign.RealEndOfDecode.spec body ScalarFP.reads body_reads encode encode_mask encode_inj
       {onto} (by decide) rfl with
    lawful := true
    lawful_fp := fun _ => rfl }}

theorem step : spec.Step := by
  change StepTheoremLawful spec
  intro c hc real _ _ x pc s ready hctx
  have exactDecode (bti : Bool) (hb : featureAt s.regs .FEAT_BTI = bti) :
      __DecodeA64 (real := real) pc (encode x) s =
        ((Sign.RealEndOfDecode.caseB body {see} bti).prog real x).run s := by
    rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
    exact decode_run real bti x _ hb (ReadyBtiStep.preparedConfig ready {see} [])
  change c ∈ [Sign.RealEndOfDecode.caseB body {see} false,
    Sign.RealEndOfDecode.caseB body {see} true] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact exactDecode false (by simpa [Atom.holds] using hctx _ (List.Mem.head _))
  · obtain rfl := List.mem_singleton.mp hc
    exact exactDecode true (by simpa [Atom.holds] using hctx _ (List.Mem.head _))

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    ScalarFP.EffectsOf (body real bti x) := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact converted_effects real bti {vec} {wide} {sign} (dst x) (src x) x.immh x.immb
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (ProgramEffects.done : ScalarFP.EffectsOf .done)

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : ScalarFP.EffectsOf (c.prog real x) :=
  Sign.RealEndOfDecode.cases_effects body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := ScalarFP.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := ScalarFP.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := ScalarFP.choices
  choices_ok c hc real _ x := (case_effects c hc real x).choices
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def generate():
    evens = " ∨ ".join(f"x = {i}#4" for i in range(16))
    nats = " ∨ ".join(f"x.toNat = {i}" for i in range(16))
    return HEADER + r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import IsaWitness.Std.Forms.ScalarFP.SignValue

/-! Exact scalar and vector SIMD fixed-point conversion witnesses.
Generated by tools/gen_simd_scaled_from_fixed_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed

private theorem highCases (x : BitVec 4) : """ + evens + r""" := by
  have bound := x.isLt
  have values : """ + nats + r""" := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

private theorem immediate (hi : BitVec 4) (lo : BitVec 3) :
    (hi +++ lo).toNat = 8 * hi.toNat + lo.toNat := by
  have low := lo.isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  omega

private def fraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    SimdFromFixed.Fraction fmt :=
  ⟨2 * fmt.bits - (hi +++ lo).toNat, by
    have low : lo.toNat < 8 := lo.isLt
    rw [immediate]
    omega⟩

private theorem decodedFraction (fmt : Format) (hi : BitVec 4) (lo : BitVec 3)
    (lower : fmt.bits ≤ 8 * hi.toNat) (upper : 8 * hi.toNat + 7 < 2 * fmt.bits) :
    ((fraction fmt hi lo lower upper).val : Int) =
      ((fmt.bits : Int) * 2) - ((hi +++ lo).toNat : Int) := by
  have low : lo.toNat < 8 := lo.isLt
  simp only [fraction, immediate]
  omega

private def selection (hi : BitVec 4) (lo : BitVec 3) : Option (Σ f : Format, SimdFromFixed.Fraction f) :=
  have bound : hi.toNat < 16 := hi.isLt
  if small : hi.toNat < 2 then none
  else if half : hi.toNat < 4 then some ⟨.half, fraction .half hi lo (by simp only [Format.bits]; omega) (by simp only [Format.bits]; omega)⟩
  else if single : hi.toNat < 8 then some ⟨.single, fraction .single hi lo (by simp only [Format.bits]; omega) (by simp only [Format.bits]; omega)⟩
  else some ⟨.double, fraction .double hi lo (by simp only [Format.bits]; omega) (by simp only [Format.bits]; omega)⟩

private def reject (bti : Bool) : Prog := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem reject_reads (bti : Bool) : (reject bti).Reads ScalarFP.reads :=
  EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl))

private theorem reject_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (reject bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private noncomputable def accepted (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) (fraction : SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) : Prog :=
  EodCases.eodW bti (SimdFromFixed.program (real := real) fmt g fraction unsigned d n)

private theorem accept_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) (fraction : SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (accepted real bti g fraction unsigned d n).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => SimdFromFixed.model (real := real) fmt g fraction unsigned d n
        (ScalarFP.rounding (fpcrAt s.regs))) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (SimdFromFixed.model_run fmt g fraction unsigned d n s cfg)).symm

private noncomputable def byFormat (real : Type) [SailReal real] [SailReal.Laws real] (bti vector wide unsigned : Bool)
    (d n : Fin 32) (fmt : Format) (fraction : SimdFromFixed.Fraction fmt) : Prog :=
  if vector then
    match fmt with
    | .half => accepted real bti (.vectorHalf wide) fraction unsigned d n
    | .single => accepted real bti (.vectorSingle wide) fraction unsigned d n
    | .double => if wide then accepted real bti .vectorDouble fraction unsigned d n else reject bti
  else accepted real bti (.scalar fmt) fraction unsigned d n

private theorem byFormat_property (P : Prog → Prop) (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) (fraction : SimdFromFixed.Fraction fmt)
    (passes : ∀ {w : Nat} (g : SimdToFixed.Geometry fmt w), P (accepted real bti g fraction unsigned d n))
    (fails : P (reject bti)) : P (byFormat real bti vector wide unsigned d n fmt fraction) := by
  cases vector
  · exact passes (.scalar fmt)
  · cases fmt
    · exact passes (.vectorHalf wide)
    · exact passes (.vectorSingle wide)
    · cases wide
      · exact fails
      · exact passes .vectorDouble

private noncomputable def converted (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) : Prog :=
  if vector && hi == 0#4 then .raise (fun _ => .Error_See "asimdimm")
  else
    match selection hi lo with
    | none => reject bti
    | some ⟨.half, f⟩ => testRegs (fun r => featureAt r .FEAT_FP16)
        (byFormat real bti vector wide unsigned d n .half f) (reject bti)
    | some ⟨.single, f⟩ => byFormat real bti vector wide unsigned d n .single f
    | some ⟨.double, f⟩ => byFormat real bti vector wide unsigned d n .double f

private theorem converted_reads (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    (converted real bti vector wide unsigned d n hi lo).Reads ScalarFP.reads := by
  have width (fmt : Format) (fraction : SimdFromFixed.Fraction fmt) :
      (byFormat real bti vector wide unsigned d n fmt fraction).Reads ScalarFP.reads :=
    byFormat_property (fun p => p.Reads ScalarFP.reads) real _ _ _ _ _ _ _ _
      (fun g => EodCases.eodW_reads ScalarFP.reads_bti bti
        (SimdFromFixed.program_reads fmt g fraction unsigned d n)) (reject_reads bti)
  unfold converted
  split
  · exact .raise (fun _ _ _ => rfl)
  · split
    · exact reject_reads bti
    · exact testRegs_reads (fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h (ScalarFP.reads_access _ (by decide)))
        (width .half _) (reject_reads bti)
    · exact width .single _
    · exact width .double _

private theorem converted_effects (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    ScalarFP.EffectsOf (converted real bti vector wide unsigned d n hi lo) := by
  have rejected : ScalarFP.EffectsOf (reject bti) := Sign.eod_effects bti (.raise _)
  have width (fmt : Format) (fraction : SimdFromFixed.Fraction fmt) :
      ScalarFP.EffectsOf (byFormat real bti vector wide unsigned d n fmt fraction) :=
    byFormat_property ScalarFP.EffectsOf real _ _ _ _ _ _ _ _
      (fun g => Sign.eod_effects bti (SimdFromFixed.program_effects fmt g fraction unsigned d n)) rejected
  unfold converted
  split
  · exact .raise _
  · split
    · exact rejected
    · exact .test (width .half _) rejected
    · exact width .single _
    · exact width .double _
""" + "\n".join(
        emit(root + shape, vector, unsigned)
        for root, unsigned in (("Scvtf", False), ("Ucvtf", True))
        for shape, vector in (("Scalar", False), ("Vector", True))
    ) + "\nend IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
