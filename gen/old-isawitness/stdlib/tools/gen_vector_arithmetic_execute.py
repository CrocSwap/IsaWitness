#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.

"""Generate exact wrapping-arithmetic execution equations and draw order."""
from argparse import ArgumentParser

from gen_reg_data import HEADER, STD

from module_header import module_source as lean_module_source


def equation(kind):
    unary = kind == "unary"
    operation = "neg" if unary else "sub"
    frozen = ("unary_diff_neg_int_sisd" if unary else "binary_uniform_add_wrapping_single_sisd")
    registers = "n" if unary else "n m"
    model_regs = "n.val" if unary else "m.val n.val"
    formula = "unaryLane g neg (readV n w r)" if unary else "binaryLane g sub (readV n w r) (readV m w r)"
    sites = [3911, 3912] if unary else [3915, 3916, 3917]
    data = ("(operand seed : BitVec w) (initial : Int)" if unary else
            "(a b seed : BitVec w) (initialA initialB : BitVec g.bits)")
    params = "operand seed initial" if unary else "a b seed initialA initialB"
    loop_args = "operand initial seed" if unary else "a b initialA initialB seed"
    lane = "unaryLane g neg operand" if unary else "binaryLane g sub a b"
    explicit_size = "(esize := g.bits) " if unary else ""
    out = "out.2" if unary else "out.2.2"
    input_reads = ("  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w" if unary else
                   "  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w\n"
                   "  let b ← Sail.BitVec.castWidth (m := w) <$> V_read m.val w")
    draw_seed = f"""  let seed ← (( do
    (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel {sites[0]})
      (Sail.Int.toNatChecked (w : Int))) ) : SailM (BitVec w) )"""
    draw_inputs = ("  let initial ← (( do (undefined_int_at (← occLabel 3912) ()) ) : SailM Int )" if unary else
                   "  let initialA ← (( do (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 3916)\n"
                   "    (Sail.Int.toNatChecked (g.bits : Int))) ) : SailM (BitVec g.bits) )\n"
                   "  let initialB ← (( do (Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← occLabel 3917)\n"
                   "    (Sail.Int.toNatChecked (g.bits : Int))) ) : SailM (BitVec g.bits) )")
    agree = "  have hn := agree_Z h n (VectorResult.reads_z n)"
    if not unary:
        agree += "\n  have hm := agree_Z h m (VectorResult.reads_z m)"
    agreement = "hn" if unary else "hn, hm"
    return f"""
def {kind}Value {{w : Nat}} (g : Shape w) ({operation} : Bool) ({registers} : Fin 32) (r : Regs) : BitVec w :=
  g.packed ({formula})

theorem {kind}Value_reads {{w : Nat}} (g : Shape w) ({operation} : Bool) ({registers} : Fin 32) :
    ReadsRegs VectorResult.reads ({kind}Value g {operation} {registers}) := by
  intro a b h
{agree}
  simp [{kind}Value, readV, {agreement}]

noncomputable def {kind}Model {{w : Nat}} (g : Shape w) ({operation} : Bool) (d {registers} : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_{frozen} d.val w g.lanes g.bits {model_regs} {operation}

private noncomputable def {kind}Write {{w : Nat}} (g : Shape w) ({operation} : Bool) (d : Fin 32) {data} :
    SailM Unit := do
  let out ← {kind}Loop {explicit_size}g.lanes {operation} {loop_args}
  V_set d.val w (Sail.BitVec.castWidth {out})

private theorem {kind}Write_run {{w : Nat}} (g : Shape w) ({operation} : Bool) (d : Fin 32) {data}
    (s : State) : {kind}Write g {operation} d {params} s = V_set d.val w (g.packed ({lane})) s := by
  have h := {kind}Loop_run g {operation} {params} s
  cases ran : {kind}Loop {explicit_size}g.lanes {operation} {loop_args} s with
  | error e t =>
    simp only [bind, EStateM.bind, ran] at h
    cases h
  | ok result t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨value, same⟩ := h
    subst t
    simp only [{kind}Write, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, value]

private noncomputable def {kind}Phases {{w : Nat}} (g : Shape w) ({operation} : Bool) (d {registers} : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
{input_reads}
{draw_seed}
{draw_inputs}
  {kind}Write g {operation} d {params}

private theorem {kind}Phases_eq {{w : Nat}} (g : Shape w) ({operation} : Bool) (d {registers} : Fin 32) :
    {kind}Model g {operation} d {registers} = {kind}Phases g {operation} d {registers} := by
  rfl

theorem {kind}Model_run {{w : Nat}} (g : Shape w) ({operation} : Bool) (d {registers} : Fin 32) :
    VectorResult.ResultEquation ({kind}Model g {operation} d {registers}) {sites}
      d ({kind}Value g {operation} {registers}) := by
  intro s
  rw [{kind}Phases_eq]
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [{kind}Phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [{kind}Phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, {kind}Write_run, {kind}Value, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil] <;> rfl

#print axioms {kind}Model_run
"""


def generate():
    return HEADER + r"""
import IsaWitness.Std.Forms.VectorArithmetic.Program

/-! Exact register reads, draw order and writes. Generated by `tools/gen_vector_arithmetic_execute.py`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic
""" + equation("unary") + equation("binary") + """
end IsaWitness.Std.Forms.VectorArithmetic
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = STD / "Forms/VectorArithmetic/Execute.lean"
    if args.check:
        assert path.read_text() == lean_module_source(generate())
    else:
        path.write_text(lean_module_source(generate()))


if __name__ == "__main__":
    main()
