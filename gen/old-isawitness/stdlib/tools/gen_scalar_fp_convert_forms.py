#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar integer/FP conversion witnesses."""

import re
from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, ROOT, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "dst", "encode_inj", "encode_mask", "encode_onto",
    "invalid", "sites", "size", "src", "tail", "valid",
    scoped_helpers=('invalid',),
)

OUTPUT = STD / "Forms/ScalarFP/ConvertForms.lean"


ROUNDINGS = {
    0: ("tiesEven", "TIEEVEN"),
    1: ("towardPositive", "POSINF"),
    2: ("towardNegative", "NEGINF"),
    3: ("towardZero", "ZERO"),
}
OTHER_TO_INT_FORMS = (
    ("Fcvtas", "M1152"), ("Fcvtau", "M1153"),
    ("Fcvtms", "M1153"), ("Fcvtmu", "M1153"),
    ("Fcvtns", "M1153"), ("Fcvtnu", "M1153"),
    ("Fcvtps", "M1154"), ("Fcvtpu", "M1154"),
)


def emit(name, unsigned, to_int=False, decoder_file=None):
    conversion = "ToInt" if to_int else "Convert"
    effects_type = "ToInt.EffectsOf" if to_int else "EffectsOf"
    eod_effects = "ToInt.eod_effects" if to_int else "Sign.eod_effects"
    cases_effects = "ToInt.cases_effects" if to_int else "Sign.RealEndOfDecode.cases_effects"
    writes = "ToInt.writes" if to_int else "ScalarFP.writes"
    registers = "x.rd (src x)" if to_int else "(dst x) x.rn"
    register = (
        "private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩" if to_int else
        "private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩"
    )
    register_name = "src" if to_int else "dst"
    fpcr_simp = (
        "    try simp only [nat, widthRun, zeroRun, EStateM.bind, EStateM.pure]\n" if to_int else
        "    simp only [fpcr_read_run, rounding_run, EStateM.bind, EStateM.pure]\n"
    )
    half_casts = ", nat, widthRun, zeroRun" if to_int else ""
    remaining_half = (
        "" if to_int else
        "  case inr.inr.inr.true =>\n    rcases AddSubImm.bit1_cases sf with rfl | rfl <;> rfl\n"
    )
    cast_simp = "zeroRun" if to_int else "Sail.Int.toNatChecked, Int.reduceToNat"
    round_state = "" if to_int else "\n        (rounding (fpcrAt s.regs))"
    file = decoder_file or ("M1154" if to_int else "M1155")
    family = "float" if decoder_file else "float_int"
    form = f"{name.lower()}_{family}_aarch64_instrs_float_convert_int"
    decoder = f"decode_{form}"
    source = (ROOT / f".model/ArmFull/Fn/{file}.lean").read_text()
    model = source.split(f"def {decoder} ", 1)[1].split("\ndef ", 1)[0]
    sites = ", ".join(re.findall(r"← occLabel (\d+)", model))
    mask, value, see = inventory(form)
    fields = (Field("sf", 31, 1), Field("ftype", 22, 2), Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (16, 3, None), (19, 2, None), (22, 2, "ftype"), (31, 1, "sf"))
    opcode = (value >> 16) & 7
    rmode = (value >> 19) & 3
    selector = ((opcode >> 1) << 2) | rmode
    control = "ftoiSelector" if to_int else "itoF"
    control_value = "true" if opcode < 2 else "false"
    use_rounding = to_int and decoder_file is not None
    tie_away = to_int and selector == 8
    rounding, sail_rounding = ("tiesAway", "TIEAWAY") if tie_away else ROUNDINGS[rmode]
    suffix = "WithRounding" if use_rounding else ""
    mode = f" .{rounding}" if use_rounding else ""
    mode_simp = "ToFixed.Rounding.model, " if use_rounding else ""
    decode_rounding = (
        f"  have decodeRound : FPDecodeRounding {rmode}#2 = "
        f"(pure .FPRounding_{sail_rounding} : SailM FPRounding) := rfl\n"
        if to_int and not tie_away else ""
    )
    fixed_round = (
        decode_rounding +
        "  have zeroRun : Sail.Int.toNatChecked (0 : Int) = 0 := rfl\n"
        "  have widthRun (sf : BitVec 1) :\n"
        "      Sail.Int.toNatChecked (if sf == 1#1 then 64 else 32 : Int) =\n"
        "        Convert.IntSize.bits (if sf == 1#1 then .doubleword else .word) := by\n"
        "    rcases AddSubImm.bit1_cases sf with rfl | rfl <;> rfl\n"
        if to_int else ""
    )
    round_rewrites = ("decodeRound, " if decode_rounding else "") + ("Bool.true_eq, " if to_int else "")
    assert unsigned == bool(opcode & 1)
    unsigned = "true" if unsigned else "false"
    encoded = encoding(form, mask, value, fields)
    bound = adapter(form, args, fields=fields, real_decoder=True)
    return f"""namespace {name}

{encoded}
{bound}
private def sites : List Nat := [{sites}]
private def size (x : Fields) : Convert.IntSize := if x.sf == 1#1 then .doubleword else .word
{register}

private noncomputable def valid (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (fmt : Format) (x : Fields) : Prog :=
  EodCases.eodW bti ({conversion}.program{suffix} (real := real) fmt (size x) {registers} {unsigned}{mode})

private noncomputable def tail (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : Prog :=
  match Format.select x.ftype with
  | none => invalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid real bti .half x) (invalid bti)
  | some .single => valid real bti .single x
  | some .double => valid real bti .double x

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x => BtiStep.bumps sites (tail real bti x)) .done).prog real x

private theorem tail_reads (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (x : Fields) :
    (tail real bti x).Reads {conversion}.reads := by
  have accepted (fmt : Format) : (valid real bti fmt x).Reads {conversion}.reads :=
    EodCases.eodW_reads {conversion}.btiReads bti ({conversion}.program{suffix}_reads fmt (size x) {registers} {unsigned}{mode})
  have rejected := invalid_reads bti
  unfold tail
  split
  · exact rejected
  · apply testRegs_reads _ (accepted .half) rejected
    exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h
      ({conversion}.access _ (by decide : Loc.field .FeatureImpl ∈ accessReads))
  · exact accepted .single
  · exact accepted .double

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads {conversion}.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact BtiStep.bumps_reads _ _ (tail_reads real bti x)
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads {conversion}.reads)

private theorem valid_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (fmt : Format) (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid real bti fmt x).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => {conversion}.execute{suffix} (real := real) fmt (size x) {registers} {unsigned}{mode}{round_state}) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    ({conversion}.execute{suffix}_run fmt (size x) {registers} {unsigned}{mode} s cfg)).symm

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    {decoder} (real := real) x.rd x.rn {opcode}#3 {rmode}#2 x.ftype x.sf s = (body real bti x).run s := by
  have selector : Sail.BitVec.extractLsb ({opcode}#3) 2 1 +++ ({rmode}#2) = {selector}#4 := by decide
  have {control} : (Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb ({selector}#4) 3 2) ==
      (0b00#2 : BitVec 2)) = {control_value} := by decide
  have unsupported : ((Sail.BitVec.castWidth (m := 4) ({selector}#4)) != 0b1101#4) = true := by decide
  have unsignedBit : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access ({opcode}#3) 0]) == 1#1) =
      {unsigned} := by decide
{fixed_round}  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rw [body, Case.ofLawful_prog, BtiStep.run_bumps]
  let t := BtiStep.bumpsState sites s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hbT : featureAt t.regs .FEAT_BTI = bti := by rwa [ht]
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := by rwa [ht]
  change _ = (tail real bti x).run t
  rcases x with ⟨sf, ftype, rn, rd⟩
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp : featureAt t.regs .FEAT_FP16 <;>
      simp (config := {{decide := true}}) only [tail, Format.select, testRegs, Prog.run_test,
        hp, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ hbT cfgT] | rw [invalid_run _ _ hbT cfgT]
    unfold {decoder}
    simp only [selector, {control}, unsupported, unsignedBit, {round_rewrites}Bool.false_eq_true, ↓reduceIte,
      bind_assoc, pure_bind]
    simp only [{conversion}.execute{suffix}, {mode_simp}{register_name}, size, Convert.IntSize.bits, Format.bits, nat,
      {cast_simp}]
    simp only [bind, EStateM.bind, PreSail.occLabel,
      undefined_FPConvOp, undefined_FPRounding, PreSail.internal_pick_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      beq_self_eq_true, ite_true]
{fpcr_simp}    try first
    | rfl
    | rcases AddSubImm.bit1_cases sf with rfl | rfl <;> rfl
    | cases __ArmCertEndOfDecode () t <;> rfl
  all_goals
    have hpS : featureAt s.regs .FEAT_FP16 = _ := ht ▸ hp
    let getHalf : SailM Int :=
      EStateM.bind (HaveFP16Ext ()) fun available =>
        if available then EStateM.pure 16
        else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ()))
    change EStateM.bind getHalf _ t = _
    simp only [getHalf, HaveFP16Ext]
    simp only [feature_run, hpS, hp, fpcr_read_run, rounding_run, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, EStateM.bind, EStateM.pure{half_casts}]
  case inr.inr.inr.false =>
    cases __ArmCertEndOfDecode () t <;> rfl
{remaining_half}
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
  · have same := List.mem_singleton.mp hc
    subst c
    exact exactDecode true (by simpa [Atom.holds] using hctx _ (List.Mem.head _))

#print axioms step

private theorem tail_effects (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : {effects_type} (tail real bti x) := by
  have accepted (fmt : Format) : {effects_type} (valid real bti fmt x) :=
    {eod_effects} bti ({conversion}.program{suffix}_effects fmt (size x) {registers} {unsigned}{mode})
  have rejected : {effects_type} (invalid bti) := {eod_effects} bti (.raise _)
  unfold tail
  split
  · exact rejected
  · exact .test (accepted .half) rejected
  · exact accepted .single
  · exact accepted .double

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


def generate(to_int=False, other_roundings=False):
    conversion = "ToInt" if to_int else "Convert"
    description = "FCVTZS and FCVTZU" if to_int else "SCVTF and UCVTF"
    names = ("Fcvtzs", "Fcvtzu") if to_int else ("Scvtf", "Ucvtf")
    definitions = emit(names[0], False, to_int) + emit(names[1], True, to_int)
    if other_roundings:
        description = "FCVTAS, FCVTAU, FCVTMS, FCVTMU, FCVTNS, FCVTNU, FCVTPS and FCVTPU"
        definitions = "".join(
            emit(name, name.endswith("u"), True, decoder_file)
            for name, decoder_file in OTHER_TO_INT_FORMS
        )
    return f"""{HEADER}
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.{conversion}Value
import IsaWitness.Std.Forms.ScalarFP.SignValue

/-! Exact scalar {description}. Generated by `tools/gen_scalar_fp_convert_forms.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.ScalarFP

private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads {conversion}.reads :=
  EodCases.eodW_reads {conversion}.btiReads bti (.raise (fun _ _ _ => rfl))

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm

{definitions}end IsaWitness.Std.Forms.ScalarFP
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path)
    directions = parser.add_mutually_exclusive_group()
    directions.add_argument("--to-int", action="store_true")
    directions.add_argument("--other-roundings", action="store_true")
    args = parser.parse_args()
    default = OUTPUT.with_name("ToIntForms.lean") if args.to_int else OUTPUT
    if args.other_roundings:
        default = OUTPUT.with_name("ToFixedForms.lean")
    output = args.output or default
    result = generate(args.to_int or args.other_roundings, args.other_roundings)
    result = lean_module_source(result, helper_scope=default.stem)
    if args.check:
        assert output.read_text() == result, output
    else:
        output.write_text(result)


if __name__ == "__main__":
    main()

