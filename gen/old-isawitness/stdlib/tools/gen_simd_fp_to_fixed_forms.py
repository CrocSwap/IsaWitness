#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact FCVTAS and FCVTAU SIMD decode bindings and witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "dst", "encode_inj", "encode_mask", "encode_onto",
    "invalid", "src", "tail", "valid",
    scoped_helpers=('invalid',),
)

OUTPUT = STD / "Forms/ScalarFP/SimdToFixedForms.lean"


BULK = ("Fcvtms", "Fcvtmu", "Fcvtns", "Fcvtnu", "Fcvtps", "Fcvtpu", "Fcvtzs", "Fcvtzu")
ROUNDINGS = ("tiesEven", "towardPositive", "towardNegative", "towardZero")
SAIL_ROUNDINGS = ("TIEEVEN", "POSINF", "NEGINF", "ZERO")


def emit(name, half, vector, bulk=False):
    precision = "fp16" if half else "float"
    shape = "simd" if vector else "sisd"
    kind = "bulk" if bulk else "tieaway"
    family = "advsimd_int" if bulk and name[-2] == "z" else "advsimd"
    form = f"{name.lower()}_{family}_aarch64_instrs_vector_arithmetic_unary_{precision}_conv_float_{kind}_{shape}"
    mask, value, see = inventory(form)
    fields = tuple(f for enabled, f in (
        (vector, Field("q", 30, 1)), (not half, Field("sz", 22, 1)),
        (True, Field("rn", 5, 5)), (True, Field("rd", 0, 5)),
    ) if enabled)
    args = [(0, 5, "rd"), (5, 5, "rn")]
    if bulk:
        args.append((12, 1, None))
    if not half:
        args.append((22, 1, "sz"))
    if bulk:
        args.append((23, 1, None))
    args.append((29, 1, None))
    if vector:
        args.append((30, 1, "q"))
    u = int(name.endswith("u"))
    sign = "true" if u else "false"
    assert u == (value >> 29) & 1
    call = " ".join([f"{(value >> lo) & 1}#1" if label is None else "x." + label for lo, _, label in args])
    program = "bulkProgram" if bulk else "program"
    model = "bulkModel" if bulk else "model"
    mode = "tiesAway"
    round_proof = ""
    round_simp = ""
    if bulk:
        upper, lower = (value >> 12) & 1, (value >> 23) & 1
        selector = 2 * upper + lower
        mode = ROUNDINGS[selector]
        round_proof = (
            f"  have decodedRounding : FPDecodeRounding ({upper}#1 +++ {lower}#1) = "
            f"(pure .FPRounding_{SAIL_ROUNDINGS[selector]} : SailM FPRounding) := rfl\n"
        )
        round_simp = "decodedRounding, "
    field_names = ", ".join(f.name for f in fields)
    splits = "".join(f"  all_goals rcases AddSubImm.bit1_cases {field} with rfl | rfl\n"
                     for field, enabled in (("q", vector), ("sz", not half)) if enabled)
    if half:
        geometry = ".vectorHalf (x.q == 1#1)" if vector else ".scalar .half"
        accepted = f"valid real bti ({geometry}) x"
        tail = f"testRegs (fun r => featureAt r .FEAT_FP16) ({accepted}) (invalid bti)"
        reads = f"""  apply testRegs_reads _ (accepted ({geometry})) rejected
  exact fun _ _ h => FeatureGate.feature_agree .FEAT_FP16 h
    (by simp [ScalarFP.reads, VectorResult.reads, accessReads])"""
        effects = f"  exact .test (accepted ({geometry})) rejected"
        gate = """  all_goals
    cases hp : featureAt s.regs .FEAT_FP16 <;>
      simp only [testRegs, Prog.run_test, hp, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
"""
        half_simp = "HaveFP16Ext, feature_run, hp, "
    else:
        single = ".vectorSingle (x.q == 1#1)" if vector else ".scalar .single"
        other = "if x.q == 1#1 then valid real bti .vectorDouble x else invalid bti" if vector else "valid real bti (.scalar .double) x"
        tail = f"if x.sz == 1#1 then {other}\n  else valid real bti ({single}) x"
        reads = f"  split\n  · {"split\n    · exact accepted .vectorDouble\n    · exact rejected" if vector else 'exact accepted (.scalar .double)'}\n  · exact accepted ({single})"
        effects = reads
        gate = ""
        half_simp = ""
    return f"""namespace {name}{'Half' if half else 'Full'}{'Vector' if vector else 'Scalar'}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields, real_decoder=True)}
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩

private noncomputable def valid (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) {{fmt : Format}} {{w : Nat}} (g : SimdToFixed.Geometry fmt w) (x : Fields) : Prog :=
  EodCases.eodW bti (SimdToFixed.{program} (real := real) fmt g .{mode} {sign} (dst x) (src x))

private noncomputable def tail (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : Prog :=
  {tail}

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x => tail real bti x) .done).prog real x

private theorem tail_reads (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : (tail real bti x).Reads ScalarFP.reads := by
  have accepted {{fmt : Format}} {{w : Nat}} (g : SimdToFixed.Geometry fmt w) :
      (valid real bti g x).Reads ScalarFP.reads :=
    EodCases.eodW_reads ScalarFP.reads_bti bti (SimdToFixed.{program}_reads fmt g .{mode} {sign} (dst x) (src x))
  have rejected := invalid_reads bti
  unfold tail
{reads}

private theorem body_reads (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    (body real bti x).Reads ScalarFP.reads := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact tail_reads real bti x
  · simpa only [body, Case.ofLawful, dite_eq_right lawful] using
      (Prog.Reads.done : (.done : Prog).Reads ScalarFP.reads)

private theorem valid_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    {{fmt : Format}} {{w : Nat}} (g : SimdToFixed.Geometry fmt w) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid real bti g x).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => SimdToFixed.{model} (real := real) fmt g .{mode} {sign} (dst x) (src x)) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (SimdToFixed.{model}_run fmt g .{mode} {sign} (dst x) (src x) s cfg)).symm

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_{form} (real := real) {call} s = (body real bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
{round_proof}  rcases x with ⟨{field_names}⟩
{splits}  all_goals
    rw [body, Case.ofLawful_prog]
    simp (config := {{decide := true}}) only [tail, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
{gate}  all_goals
    first | rw [valid_run real _ _ _ _ hb cfg] | rw [invalid_run _ _ hb cfg]
    unfold decode_{form}
    simp (config := {{decide := true}}) only [SimdToFixed.{model}, SimdToFixed.Geometry.lanes, ToFixed.Rounding.model,
      Format.bits, IsaWitness.Std.Forms.VectorLogical.dataSize, src, dst, nat, {half_simp}{round_simp}Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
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
  · have same := List.mem_singleton.mp hc
    subst c
    exact exactDecode true (by simpa [Atom.holds] using hctx _ (List.Mem.head _))

private theorem tail_effects (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : ScalarFP.EffectsOf (tail real bti x) := by
  have accepted {{fmt : Format}} {{w : Nat}} (g : SimdToFixed.Geometry fmt w) :
      ScalarFP.EffectsOf (valid real bti g x) :=
    Sign.eod_effects bti (SimdToFixed.{program}_effects fmt g .{mode} {sign} (dst x) (src x))
  have rejected : ScalarFP.EffectsOf (invalid bti) := Sign.eod_effects bti (.raise _)
  unfold tail
{effects}

private theorem body_effects (real : Type) [SailReal real] (bti : Bool) (x : Fields) :
    ScalarFP.EffectsOf (body real bti x) := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [body, Case.ofLawful_prog]
    exact tail_effects real bti x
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

end {name}{'Half' if half else 'Full'}{'Vector' if vector else 'Scalar'}
"""


OPEN_FORMS = """open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.ScalarFP

"""

INVALID = """private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

"""

INVALID_LEMMAS = """private theorem invalid_reads (bti : Bool) : (invalid bti).Reads ScalarFP.reads :=
  EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl))

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
"""


IMPORTS = (
    "IsaWitness.Std.Decode.SimdSegments",
    "IsaWitness.Std.Forms.ScalarFP.SimdToFixed",
    "IsaWitness.Std.Forms.ScalarFP.SignValue",
)
BULK_MODULE = "IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms"
END_FORMS = "\nend IsaWitness.Std.Forms.ScalarFP\n"


def form_header(imports, description):
    imports = "\n".join(f"import {module}" for module in imports)
    doc = f"/-! {description}. Generated by tools/gen_simd_fp_to_fixed_forms.py. -/"
    return f"{HEADER}{imports}\n\n{doc}\n{OPEN_FORMS}"


def emit_forms(names, *, bulk):
    return "\n".join(
        emit(name, half, vector, bulk)
        for name in names
        for vector in (False, True)
        for half in (True, False)
    )


def generate():
    header = form_header(IMPORTS, "Exact SIMD FCVTAS and FCVTAU witnesses")
    return header + INVALID + INVALID_LEMMAS + emit_forms(("Fcvtas", "Fcvtau"), bulk=False) + END_FORMS


def bulk_sources(output):
    split_dir = output.with_suffix("")
    shared = form_header(IMPORTS, "Shared helper for SIMD bulk FP-to-integer conversion")
    shared += INVALID + END_FORMS
    sources = {split_dir / "Shared.lean": shared}
    leaves = [f"{BULK_MODULE}.Shared"]
    for name in BULK:
        header = form_header((f"{BULK_MODULE}.Shared",), f"Exact SIMD {name.upper()} witnesses")
        header += "open SimdBulkToFixedForms (invalid)\n\n"
        proof = emit_forms((name,), bulk=True)
        sources[split_dir / f"{name}.lean"] = header + INVALID_LEMMAS + proof + END_FORMS
        leaves.append(f"{BULK_MODULE}.{name}")
    description = "/-! Exact SIMD bulk FP-to-integer conversion witnesses. Generated by tools/gen_simd_fp_to_fixed_forms.py. -/"
    sources[output] = HEADER + "".join(f"import {module}\n" for module in leaves) + f"\n{description}\n"
    return sources


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bulk", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = args.output or (OUTPUT.with_name("SimdBulkToFixedForms.lean") if args.bulk else OUTPUT)
    sources = bulk_sources(output) if args.bulk else {output: generate()}
    helper_scope = "SimdBulkToFixedForms" if args.bulk else OUTPUT.stem
    for path, value in sources.items():
        value = lean_module_source(value, helper_scope=helper_scope)
        if args.check:
            assert path.read_text() == value, path
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(value)


if __name__ == "__main__":
    main()
