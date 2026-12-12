#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar fixed-point conversion witnesses."""

import re
from argparse import ArgumentParser
from pathlib import Path
from string import Template

from gen_reg_data import Field, HEADER, MODEL, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "accept", "body", "body_reads", "byWidth", "case_effects", "dst", "encode_inj",
    "encode_mask", "encode_onto", "reject", "sites", "src", "tail",
)

OUTPUT = STD / "Forms/ScalarFP/ToIntScaledForms.lean"


def emit(name, unsigned, from_int):
    form = f"{name.lower()}_float_fix_aarch64_instrs_float_convert_fix"
    mask, value, see = inventory(form)
    assert mask == 0x7F3F0000
    opcode = (value >> 16) & 7
    rmode = 0 if from_int else 3
    selector = 4 if from_int else 3
    assert opcode == (2 if from_int else 0) + int(unsigned) and ((value >> 19) & 3) == rmode
    conversion = "Convert" if from_int else "ToInt"
    writes = "ScalarFP.writes" if from_int else "ToInt.writes"
    effects_type = "ScalarFP.EffectsOf" if from_int else "ToInt.EffectsOf"
    cases_effects = "Sign.RealEndOfDecode.cases_effects" if from_int else "ToInt.cases_effects"
    read_regs = "(dst x) x.rn" if from_int else "x.rd (src x)"
    raw_reg = "dst" if from_int else "src"
    registers = ("private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩" if from_int else
                 "private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩")
    round_simp = "fpcr_read_run, rounding_run, " if from_int else ""

    sign = "true" if unsigned else "false"
    fields = (Field("sf", 31, 1), Field("ftype", 22, 2), Field("scale", 10, 6),
              Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (10, 6, "scale"), (16, 3, None), (19, 2, None),
            (22, 2, "ftype"), (31, 1, "sf"))
    decoder = f"decode_{form}"
    file = "M1157.lean" if unsigned or from_int else "M1156.lean"
    source = MODEL.with_name(file).read_text().split(f"def {decoder} ", 1)[1].split("\ndef ", 1)[0]
    sites = re.findall(r"occLabel (\d+)", source)
    assert len(sites) == 3
    draws = ", ".join(sites)
    return f"""namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields, real_decoder=True)}
{registers}
private def sites : List Nat := [{draws}]

private noncomputable def tail (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : Prog :=
  match Format.select x.ftype with
  | none => reject bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16)
      (byWidth real bti .half {sign} {read_regs} x.sf x.scale) (reject bti)
  | some .single => byWidth real bti .single {sign} {read_regs} x.sf x.scale
  | some .double => byWidth real bti .double {sign} {read_regs} x.sf x.scale

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x => BtiStep.bumps sites (tail real bti x)) .done).prog real x

private theorem tail_reads (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (x : Fields) :
    (tail real bti x).Reads {conversion}.reads := by
  unfold tail
  split
  · exact reject_reads bti
  · exact testRegs_reads (fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h ({conversion}.access _ (by decide)))
      (byWidth_reads real bti .half {sign} {read_regs} x.sf x.scale) (reject_reads bti)
  · exact byWidth_reads real bti .single {sign} {read_regs} x.sf x.scale
  · exact byWidth_reads real bti .double {sign} {read_regs} x.sf x.scale

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads {conversion}.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact BtiStep.bumps_reads _ _ (tail_reads real bti x)
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads {conversion}.reads)

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) x.rd x.rn x.scale {opcode}#3 {rmode}#2 x.ftype x.sf s = (body real bti x).run s := by
  have selector : BitVec.setWidth 4 (Sail.BitVec.extractLsb {opcode}#3 2 1 +++ {rmode}#2) = {selector}#4 := by decide
  have signed : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access {opcode}#3 0]) == 1#1) = {sign} := by decide
  rw [body, Case.ofLawful_prog, BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have keep : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [keep]
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [keep]
  change _ = (tail real bti x).run t
  rcases x with ⟨sf, ftype, scale, rn, rd⟩
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp : featureAt t.regs .FEAT_FP16 <;>
      simp (config := {{decide := true}}) only [tail, Format.select, testRegs, Prog.run_test,
        hp, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hpS : featureAt s.regs .FEAT_FP16 = _ := keep ▸ hp
    first | rw [byWidth_run real _ _ _ _ _ _ _ _ hbT cfgT] | rw [reject_run _ _ hbT cfgT]
    unfold {decoder}
    simp only [selector, signed, HaveFP16Ext, feature_run, hpS, hp,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, bind_assoc, pure_bind]
    simp only [bind, EStateM.bind, PreSail.occLabel, undefined_FPConvOp, undefined_FPRounding,
      PreSail.internal_pick_at, PreSail.undefined_bool_at, PreSail.chooseAt, modifyGet,
      MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe, MonadStateOf.get,
      EStateM.get, {round_simp}feature_run, hpS, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
    try simp only [rawWidth, {raw_reg}, {round_simp}EStateM.bind, EStateM.pure]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t | skip
  all_goals
    let getHalf : SailM Int :=
      EStateM.bind (IsFeatureImplemented .FEAT_FP16) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, EStateM.bind, feature_run, hpS, hp, EStateM.pure,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals first | rfl | exact rejectSequence (α := Int) _ t

noncomputable def spec : FormSpec form :=
  {{ Sign.RealEndOfDecode.spec body {conversion}.reads body_reads encode encode_mask encode_inj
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

private theorem tail_effects (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (x : Fields) :
    {effects_type} (tail real bti x) := by
  have rejected := reject_effects bti
  unfold tail
  split
  · exact rejected
  · exact .test (byWidth_effects real bti .half {sign} {read_regs} x.sf x.scale) rejected
  · exact byWidth_effects real bti .single {sign} {read_regs} x.sf x.scale
  · exact byWidth_effects real bti .double {sign} {read_regs} x.sf x.scale

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    {effects_type} (body real bti x) := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact .bumps sites (tail_effects real bti x)
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (ProgramEffects.done : {effects_type} .done)

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : {effects_type} (c.prog real x) :=
  {cases_effects} body form.seeIndex body_effects c hc real x

noncomputable def effects : FormEffects spec where
  writes := {writes}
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


def generate(from_int=False):
    template = HEADER + r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.${conversion}Value
import IsaWitness.Std.Forms.ScalarFP.SignValue

/-! Exact scalar fixed-point conversion witnesses. Generated by tools/gen_scalar_fp_to_int_scaled_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP.${namespace}

open Convert (IntSize)

open Convert.FixedImmediate

private def reject (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem reject_reads (bti : Bool) : (reject bti).Reads ${conversion}.reads :=
  EodCases.eodW_reads ${conversion}.btiReads bti (.raise (fun _ _ _ => rfl))

private theorem reject_effects (bti : Bool) : ${effects_type} (reject bti) :=
  ${eod_effects} bti (.raise _)

private theorem reject_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (reject bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

private theorem rejectSequence {α : Type} (tail : α → SailM Unit) (s : State) :
    EStateM.bind (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))) tail s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  simp only [EStateM.bind]
  cases h : __ArmCertEndOfDecode () s <;> simp only [h, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw] <;> rfl

private noncomputable def accept (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (unsigned : Bool) ${dst_arg} ${src_arg}
    (size : IntSize) (fraction : Fin size.bits) : Prog :=
  EodCases.eodW bti (${conversion}.programScaled (real := real) fmt size d n unsigned fraction)

private noncomputable def byWidth (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) ${dst_arg} ${src_arg}
    (sf : BitVec 1) (scale : BitVec 6) : Prog :=
  if sf == 1#1 then accept real bti fmt unsigned d n .doubleword (doubleFraction scale)
  else if legal : scale.msb then accept real bti fmt unsigned d n .word (wordFraction scale legal)
  else reject bti

private theorem byWidth_reads (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) ${dst_arg} ${src_arg}
    (sf : BitVec 1) (scale : BitVec 6) :
    (byWidth real bti fmt unsigned d n sf scale).Reads ${conversion}.reads := by
  have acceptReads (size : IntSize) (f : Fin size.bits) :
      (accept real bti fmt unsigned d n size f).Reads ${conversion}.reads :=
    EodCases.eodW_reads ${conversion}.btiReads bti (${conversion}.programScaled_reads fmt size d n unsigned f)
  unfold byWidth
  split
  · exact acceptReads _ _
  · split
    · exact acceptReads _ _
    · exact reject_reads bti

private theorem byWidth_effects (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) ${dst_arg} ${src_arg}
    (sf : BitVec 1) (scale : BitVec 6) :
    ${effects_type} (byWidth real bti fmt unsigned d n sf scale) := by
  have acceptEffects (size : IntSize) (f : Fin size.bits) :
      ${effects_type} (accept real bti fmt unsigned d n size f) :=
    ${eod_effects} bti (${conversion}.programScaled_effects fmt size d n unsigned f)
  unfold byWidth
  split
  · exact acceptEffects _ _
  · split
    · exact acceptEffects _ _
    · exact reject_effects bti

private noncomputable def rawWidth {real : Type} [SailReal real] (fmt : Format) (unsigned : Bool)
    ${dst_arg} ${src_arg} (sf : BitVec 1) (scale : BitVec 6) : SailM Unit := do
  if (sf == 0#1) && ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access scale 5])) == 0#1) then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else
${predecode}    __ArmCertEndOfDecode ()
    execute_aarch64_instrs_float_convert_fix (real := real) ${d_value} fmt.bits
      (Sail.Int.toNatChecked (64 -i (BitVec.toNat scale)))
      (Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int))
      ${n_value} ${execute_op} ${mode} unsigned

private theorem byWidth_run (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (unsigned : Bool) ${dst_arg} ${src_arg}
    (sf : BitVec 1) (scale : BitVec 6) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (byWidth real bti fmt unsigned d n sf scale).run s = rawWidth (real := real) fmt unsigned d n sf scale s := by
  have acceptedRun (size : IntSize) (fraction : Fin size.bits) :
      (accept real bti fmt unsigned d n size fraction).run s = EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => ${conversion}.executeScaled (real := real) fmt size d n unsigned fraction${mode_argument}) s :=
    (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (${conversion}.executeScaled_run fmt size d n unsigned fraction s cfg)).symm
  rcases AddSubImm.bit1_cases sf with rfl | rfl <;>
    cases h : scale.msb <;>
    simp (config := {decide := true}) only [byWidth, rawWidth, scaleMsb, h, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, Bool.true_and, Bool.false_and,
      ↓reduceIte, ↓reduceDIte, reject_run _ _ hb cfg, acceptedRun, ${conversion}.executeScaled,
      fracNat, ${width_simp}IntSize.bits, wordFraction, doubleFraction] <;> rfl
"""
    header = Template(template).substitute(
        conversion="Convert" if from_int else "ToInt",
        namespace="FromIntScaled" if from_int else "ToIntScaled",
        effects_type="ScalarFP.EffectsOf" if from_int else "ToInt.EffectsOf",
        eod_effects="Sign.eod_effects" if from_int else "ToInt.eod_effects",
        dst_arg="(d : Fin 32)" if from_int else "(d : BitVec 5)",
        src_arg="(n : BitVec 5)" if from_int else "(n : Fin 32)",
        d_value="d.val" if from_int else "d.toNat",
        n_value="n.toNat" if from_int else "n.val",
        predecode="    let fpcr ← FPCR_read ()\n    let mode ← FPRoundingMode fpcr\n" if from_int else "",
        execute_op=".FPConvOp_CVT_ItoF" if from_int else ".FPConvOp_CVT_FtoI",
        mode="mode" if from_int else ".FPRounding_ZERO",
        mode_argument=" (rounding (fpcrAt s.regs))" if from_int else "",
        width_simp="fpcr_read_run, rounding_run, Bind.bind, EStateM.bind, " if from_int else "ToInt.fracBits, ",
    )
    names = ("Scvtf", "Ucvtf") if from_int else ("Fcvtzs", "Fcvtzu")
    namespace = "FromIntScaled" if from_int else "ToIntScaled"
    return header + "\n".join(emit(name, i == 1, from_int) for i, name in enumerate(names)) + (
        f"\nend IsaWitness.Std.Forms.ScalarFP.{namespace}\n"
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--from-int", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    default = OUTPUT.with_name("FromIntScaledForms.lean") if args.from_int else OUTPUT
    output = args.output or default
    source = generate(args.from_int)
    source = lean_module_source(source)
    if args.check:
        assert output.read_text() == source, output
    else:
        output.write_text(source)


if __name__ == "__main__":
    main()
