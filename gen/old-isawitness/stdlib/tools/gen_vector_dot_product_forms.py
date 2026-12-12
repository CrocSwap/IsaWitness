#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact bindings for uniform and indexed signed/unsigned vector dot products."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory
from simd_route_binding import adapter

from module_header import module_renderer

lean_module_source = module_renderer(
    "body", "body_reads", "case_effects", "checked", "dst", "encode_inj", "encode_mask",
    "encode_onto", "reg", "source", "src1", "src2",
)

OUTPUT = STD / "Forms/VectorArithmetic/DotProductForms.lean"


def emit(unsigned, indexed):
    name = ("Udot" if unsigned else "Sdot") + ("Element" if indexed else "Vector")
    op = "udot" if unsigned else "sdot"
    suffix = "element_dotp" if indexed else "uniform_mul_int_dotp"
    form = f"{op}_advsimd_{'elt' if indexed else 'vec'}_aarch64_instrs_vector_arithmetic_binary_{suffix}"
    mask, value, see = inventory(form)
    common = (Field("q", 30, 1), Field("size", 22, 2), Field("rn", 5, 5), Field("rd", 0, 5))
    fields = common + ((Field("h", 11, 1), Field("rm", 16, 4), Field("m", 20, 1), Field("l", 21, 1))
                       if indexed else (Field("rm", 16, 5),))
    args = ((0, 5, "rd"), (5, 5, "rn")) + (
        ((11, 1, "h"), (16, 4, "rm"), (20, 1, "m"), (21, 1, "l")) if indexed else ((16, 5, "rm"),)
    ) + ((22, 2, "size"), (29, 1, None), (30, 1, "q"))
    call = " ".join("x." + f if f else f"{int(unsigned)}#1" for _, _, f in args)
    source = f".indexed ⟨(x.h +++ x.l).toNat, (x.h +++ x.l).isLt⟩" if indexed else ".uniform"
    source_reg = "(x.m +++ x.rm)" if indexed else "x.rm"
    signed = "false" if unsigned else "true"
    order = ", ".join(f.name for f in sorted(fields, key=lambda f: f.low, reverse=True))
    return f"""namespace {name}

{encoding(form, mask, value, fields)}
{adapter(form, args, fields=fields)}
private def source ({"x" if indexed else "_"} : Fields) : DotProduct.Source := {source}
private def dst (x : Fields) : Fin 32 := reg x.rd
private def src1 (x : Fields) : Fin 32 := reg x.rn
private def src2 (x : Fields) : Fin 32 := reg {source_reg}

private noncomputable def body (bti : Bool) (x : Fields) : Prog :=
  checked bti (source x) (x.q == 1#1) {signed} (dst x) (src1 x) (src2 x) x.size

private theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads ScalarFP.reads :=
  checked_reads bti (source x) _ {signed} (dst x) (src1 x) (src2 x) x.size

private theorem decode_run (bti : Bool) (x : Fields) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    decode_{form} {call} s = (body bti x).run s := by
  have nat (k : Nat) : Sail.Int.toNatChecked (k : Int) = k := by simp
  rw [body, checked_run _ _ _ _ _ _ _ _ _ hb cfg]
  rcases x with ⟨{order}⟩
  rcases Regime.bit1_cases q with rfl | rfl
  all_goals rcases ScalarFP.format_cases size with rfl | rfl | rfl | rfl
  all_goals
    unfold decode_{form}
    simp (config := {{decide := true}}) only [source, dst, src1, src2, reg, DotProduct.model, HaveDOTPExt,
      FeatureGate.guard, feature_run, BitVec.reduceBEq, nat, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
      Bool.not_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
  all_goals
    cases hf : featureAt s.regs .FEAT_DotProd <;>
      simp (config := {{decide := true}}) only [hf, Bool.false_eq_true, Bool.true_eq, Bool.not_false,
        Bool.not_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure]
  all_goals first | rfl | cases __ArmCertEndOfDecode () s <;> rfl

private theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  exact decode_run bti x _ hb (ReadyBtiStep.preparedConfig ready {see} [])

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] ScalarFP.reads body_reads encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : spec.Step := EodCases.spec_step decode_eq

private theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) : ScalarFP.EffectsOf (c.prog real x) :=
  Sign.RealEndOfDecode.cases_effects (fun _ _ => body) form.seeIndex
    (fun _ _ bti x => checked_effects bti (source x) _ {signed} (dst x) (src1 x) (src2 x) x.size)
    c hc real x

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


PREAMBLE = r"""
import IsaWitness.Std.Decode.SimdSegments
import IsaWitness.Std.Forms.VectorArithmetic.DotProduct
import IsaWitness.Std.Forms.ScalarFP.SignValue
import IsaWitness.Std.Kit.Regime

/-! Exact SIMD dot-product forms. Generated by tools/gen_vector_dot_product_forms.py. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic

private def reg (b : BitVec 5) : Fin 32 := ⟨b.toNat, b.isLt⟩

private noncomputable def checked (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) : Prog :=
  let reject := EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))
  if size == 2#2 then
    testRegs (fun r => featureAt r .FEAT_DotProd)
      (EodCases.eodW bti (DotProduct.program source wide signed d n m)) reject
  else reject

private theorem checked_reads (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) : (checked bti source wide signed d n m size).Reads ScalarFP.reads := by
  have reject := EodCases.eodW_reads ScalarFP.reads_bti bti
    (.raise (fun _ _ _ => rfl) : (Prog.raise fun _ => .Error_Undefined ()).Reads ScalarFP.reads)
  unfold checked
  split
  · exact testRegs_reads (fun _ _ h => FeatureGate.feature_agree .FEAT_DotProd h (ScalarFP.reads_access _ (by decide)))
      (EodCases.eodW_reads ScalarFP.reads_bti bti (DotProduct.program_reads source wide signed d n m)) reject
  · exact reject

private theorem checked_effects (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) : ScalarFP.EffectsOf (checked bti source wide signed d n m size) := by
  have reject : ScalarFP.EffectsOf (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))) :=
    Sign.eod_effects bti (.raise _)
  unfold checked
  split
  · exact .test (Sign.eod_effects bti (DotProduct.program_effects source wide signed d n m)) reject
  · exact reject

private theorem checked_run (bti : Bool) (source : DotProduct.Source) (wide signed : Bool)
    (d n m : Fin 32) (size : BitVec 2) (s : State) (hb : featureAt s.regs .FEAT_BTI = bti)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (checked bti source wide signed d n m size).run s =
    (FeatureGate.guard .FEAT_DotProd
      (if size == 2#2 then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n m)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())))
      (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())))) s := by
  have reject : (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s :=
    (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0 rfl).symm
  have accept : (EodCases.eodW bti (DotProduct.program source wide signed d n m)).run s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => DotProduct.model source wide signed d n m) s :=
    (EodCases.eod_bind bti _ _ s hb cfg.aarch64 cfg.aa64el0
      (DotProduct.model_run source wide signed d n m s cfg)).symm
  cases hs : size == 2#2 <;> cases hf : featureAt s.regs .FEAT_DotProd <;>
    simp only [checked, hs, hf, FeatureGate.guard, testRegs, Prog.run_test, feature_run, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, Bind.bind, EStateM.bind, reject, accept]

"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = HEADER + PREAMBLE + "\n".join(
        emit(unsigned, indexed) for indexed in (False, True) for unsigned in (False, True)
    ) + "\nend IsaWitness.Std.Forms.VectorArithmetic\n"
    source = lean_module_source(source)
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
