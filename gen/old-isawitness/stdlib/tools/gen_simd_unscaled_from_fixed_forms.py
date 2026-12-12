#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar and vector SIMD fixed-point SCVTF and UCVTF witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "accepted", "body", "body_reads", "byFormat", "case_effects", "converted", "dst",
    "encode_inj", "encode_mask", "encode_onto", "reject", "src",
)

OUTPUT = STD / "Forms/ScalarFP/SimdUnscaledFromFixedForms.lean"


def emit(name, vector, unsigned, half):
    shape = "simd" if vector else "sisd"
    root = "Ucvtf" if unsigned else "Scvtf"
    width = "fp16" if half else "float"
    form = f"{root.lower()}_advsimd_int_aarch64_instrs_vector_arithmetic_unary_{width}_conv_int_{shape}"
    mask, value, see = inventory(form)
    fields = (Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"))
    if not half:
        fields = (Field("sz", 22, 1),) + fields
        args += ((22, 1, "sz"),)
    args += ((29, 1, None),)
    if vector:
        fields = (Field("q", 30, 1),) + fields
        args += ((30, 1, "q"),)
    call = " ".join("x." + field if field else f"{int(unsigned)}#1" for _, _, field in args)
    order = ", ".join(f.name for f in fields)
    wide = "(x.q == 1#1)" if vector else "false"
    vec = "true" if vector else "false"
    sign = "true" if unsigned else "false"
    splitq = "  rcases AddSubImm.bit1_cases q with rfl | rfl\n" if vector else ""
    splitsz = "  all_goals rcases AddSubImm.bit1_cases sz with rfl | rfl\n" if not half else ""
    fmt = "Format.half" if half else "(if x.sz == 0#1 then Format.single else Format.double)"
    decoder = "decode_" + form
    return f"""namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields, real_decoder=True)}
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x =>
    converted real bti {vec} {wide} {sign} (dst x) (src x) {fmt}) .done).prog real x

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads ScalarFP.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact converted_reads real bti {vec} {wide} {sign} (dst x) (src x) {fmt}
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads ScalarFP.reads)

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) {call} s = (body real bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [body, Case.ofLawful_prog]
  rcases x with ⟨{order}⟩
{splitq}{splitsz}  all_goals
    simp (config := {{decide := true}}) only [converted, byFormat, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
      Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte]
  all_goals
    try (cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte])
  all_goals
    first | rw [accept_run real _ _ _ _ _ _ hb cfg] | rw [reject_run _ _ hb cfg] | skip
  all_goals
    unfold {decoder}
    simp (config := {{decide := true}}) only [SimdFromFixed.unscaledModel, SimdToFixed.Geometry.lanes,
      Format.bits, IsaWitness.Std.Forms.VectorLogical.dataSize, src, dst, nat, HaveFP16Ext, feature_run,
      Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte, bind, EStateM.bind,
      pure, EStateM.pure, Prog.run_raise]
  all_goals
    try simp only [hp, Bool.false_eq_true, Bool.true_eq, Bool.not_false, Bool.not_true, ↓reduceIte]
  all_goals first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

noncomputable def spec : FormSpec form :=
  {{ Sign.RealEndOfDecode.spec body ScalarFP.reads body_reads encode encode_mask encode_inj
       (fun w h _ => encode_onto w h) (by decide) rfl with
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
    exact converted_effects real bti {vec} {wide} {sign} (dst x) (src x) {fmt}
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
    return HEADER + r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import IsaWitness.Std.Forms.ScalarFP.SignValue

/-! Exact scalar and vector SIMD integer-to-floating conversion witnesses.
Generated by tools/gen_simd_unscaled_from_fixed_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed

private def reject (bti : Bool) : Prog := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem reject_reads (bti : Bool) : (reject bti).Reads ScalarFP.reads :=
  EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl))

private theorem reject_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (reject bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private noncomputable def accepted (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) : Prog :=
  EodCases.eodW bti (SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n)

private theorem accept_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (accepted real bti g unsigned d n).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => SimdFromFixed.unscaledModel (real := real) fmt g unsigned d n) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (SimdFromFixed.unscaledModel_run fmt g unsigned d n s cfg)).symm

private noncomputable def byFormat (real : Type) [SailReal real] [SailReal.Laws real] (bti vector wide unsigned : Bool)
    (d n : Fin 32) (fmt : Format) : Prog :=
  if vector then
    match fmt with
    | .half => accepted real bti (.vectorHalf wide) unsigned d n
    | .single => accepted real bti (.vectorSingle wide) unsigned d n
    | .double => if wide then accepted real bti .vectorDouble unsigned d n else reject bti
  else accepted real bti (.scalar fmt) unsigned d n

private theorem byFormat_property (P : Prog → Prop) (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format)
    (passes : ∀ {w : Nat} (g : SimdToFixed.Geometry fmt w), P (accepted real bti g unsigned d n))
    (fails : P (reject bti)) : P (byFormat real bti vector wide unsigned d n fmt) := by
  cases vector
  · exact passes (.scalar fmt)
  · cases fmt
    · exact passes (.vectorHalf wide)
    · exact passes (.vectorSingle wide)
    · cases wide
      · exact fails
      · exact passes .vectorDouble

private noncomputable def converted (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) : Prog :=
  match fmt with
  | .half => testRegs (fun r => featureAt r .FEAT_FP16)
      (byFormat real bti vector wide unsigned d n .half) (reject bti)
  | .single => byFormat real bti vector wide unsigned d n .single
  | .double => byFormat real bti vector wide unsigned d n .double

private theorem converted_reads (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) :
    (converted real bti vector wide unsigned d n fmt).Reads ScalarFP.reads := by
  have width (prec : Format) : (byFormat real bti vector wide unsigned d n prec).Reads ScalarFP.reads :=
    byFormat_property (fun p => p.Reads ScalarFP.reads) real _ _ _ _ _ _ _
      (fun g => EodCases.eodW_reads ScalarFP.reads_bti bti
        (SimdFromFixed.unscaledProgram_reads prec g unsigned d n)) (reject_reads bti)
  cases fmt
  · exact testRegs_reads (fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h (ScalarFP.reads_access _ (by decide)))
      (width .half) (reject_reads bti)
  · exact width .single
  · exact width .double

private theorem converted_effects (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) :
    ScalarFP.EffectsOf (converted real bti vector wide unsigned d n fmt) := by
  have rejected : ScalarFP.EffectsOf (reject bti) := Sign.eod_effects bti (.raise _)
  have width (prec : Format) : ScalarFP.EffectsOf (byFormat real bti vector wide unsigned d n prec) :=
    byFormat_property ScalarFP.EffectsOf real _ _ _ _ _ _ _
      (fun g => Sign.eod_effects bti (SimdFromFixed.unscaledProgram_effects prec g unsigned d n)) rejected
  cases fmt
  · exact .test (width .half) rejected
  · exact width .single
  · exact width .double
""" + "\n".join(
        emit(root + shape + ("Half" if half else "Float"), vector, unsigned, half)
        for root, unsigned in (("Scvtf", False), ("Ucvtf", True))
        for shape, vector in (("Scalar", False), ("Vector", True))
        for half in (True, False)
    ) + "\nend IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed\n"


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
