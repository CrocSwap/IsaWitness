#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact scalar and vector FCVTXN SIMD witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "dst", "encode_inj", "encode_mask", "encode_onto",
    "invalid", "src", "tail", "valid",
    helper_scope="SimdOddNarrowForms", scoped_helpers=('invalid',),
)

OUTPUT = STD / "Forms/ScalarFP/SimdOddNarrowForms.lean"


def emit(vector):
    shape = "simd" if vector else "sisd"
    name = "FcvtxnVector" if vector else "FcvtxnScalar"
    form = f"fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_{shape}"
    mask, value, see = inventory(form)
    assert (mask, value, see) == ((0xBFBFFC00, 0x2E216800, 333) if vector else (0xFFBFFC00, 0x7E216800, 332))
    fields = (Field("sz", 22, 1), Field("rn", 5, 5), Field("rd", 0, 5))
    args = ((0, 5, "rd"), (5, 5, "rn"), (22, 1, "sz"))
    if vector:
        fields = (Field("q", 30, 1),) + fields
        args += ((30, 1, "q"),)
    call = " ".join("x." + field for _, _, field in args)
    field_names = ", ".join(f.name for f in fields)
    split_fields = ("q", "sz") if vector else ("sz",)
    splits = "".join(f"  all_goals rcases IsaWitness.Std.Forms.AddSubImm.bit1_cases {field} with rfl | rfl\n" for field in split_fields)
    geometry = ".vector (x.q == 1#1)" if vector else ".scalar"
    tail = f"if x.sz == 0#1 then invalid bti else valid real bti ({geometry}) x"
    reads = f"  split\n  · exact rejected\n  · exact accepted ({geometry})"
    effects = reads
    return f"""namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields, real_decoder=True)}
private def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
private def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩

private noncomputable def valid (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (g : SimdOddNarrow.Shape) (x : Fields) : Prog :=
  EodCases.eodW bti (SimdOddNarrow.program (real := real) g (dst x) (src x))

private noncomputable def tail (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : Prog :=
  {tail}

private noncomputable def body (real : Type) [SailReal real] (bti : Bool) (x : Fields) : Prog :=
  (Case.ofLawful [] (fun real _ _ x => tail real bti x) .done).prog real x

private theorem tail_reads (real : Type) [SailReal real] [SailReal.Laws real]
    (bti : Bool) (x : Fields) : (tail real bti x).Reads ScalarFP.reads := by
  have accepted (g : SimdOddNarrow.Shape) :
      (valid real bti g x).Reads ScalarFP.reads :=
    EodCases.eodW_reads ScalarFP.reads_bti bti (SimdOddNarrow.program_reads g (dst x) (src x))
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
    (g : SimdOddNarrow.Shape) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (valid real bti g x).run s = EStateM.bind (__ArmCertEndOfDecode ())
      (fun _ => SimdOddNarrow.execute (real := real) g (dst x) (src x)) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
    (SimdOddNarrow.execute_run g (dst x) (src x) s cfg)).symm

private theorem decode_run (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool)
    (x : Fields) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_{form} (real := real) {call} s = (body real bti x).run s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨{field_names}⟩
{splits}  all_goals
    rw [body, Case.ofLawful_prog]
    simp (config := {{decide := true}}) only [tail, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals
    first | rw [valid_run real _ _ _ _ hb cfg] | rw [invalid_run _ _ hb cfg]
    unfold decode_{form}
    simp (config := {{decide := true}}) only [SimdOddNarrow.execute, SimdOddNarrow.Shape.lanes, SimdOddNarrow.Shape.width,
      SimdOddNarrow.Shape.part, src, dst, nat, Bool.false_eq_true,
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
  have accepted (g : SimdOddNarrow.Shape) :
      ScalarFP.EffectsOf (valid real bti g x) :=
    Sign.eod_effects bti (SimdOddNarrow.program_effects g (dst x) (src x))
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

end {name}
"""

def generate():
    return HEADER + """import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.ScalarFP.SimdOddNarrowValue
import IsaWitness.Std.Forms.ScalarFP.SignValue
import IsaWitness.Std.Kit.GprResult

/-! Exact SIMD FCVTXN witnesses. Generated by tools/gen_fcvtxn_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.ScalarFP

private def invalid (bti : Bool) : Prog :=
  EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))

private theorem invalid_reads (bti : Bool) : (invalid bti).Reads ScalarFP.reads :=
  EodCases.eodW_reads ScalarFP.reads_bti bti (.raise (fun _ _ _ => rfl))

private theorem invalid_run (bti : Bool) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (invalid bti).run s = (do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ()) : SailM Unit) s :=
  (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
""" + "\n".join(emit(vector) for vector in (False, True)) + "\nend IsaWitness.Std.Forms.ScalarFP\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = args.output or OUTPUT
    value = generate()
    value = lean_module_source(value)
    if args.check:
        assert output.read_text() == value, output
    else:
        output.write_text(value)


if __name__ == "__main__":
    main()
