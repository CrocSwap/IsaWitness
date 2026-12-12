#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the DCPS1, DCPS2 and DCPS3 step witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS, IMM16
from module_header import module_renderer

OUTPUT = STD / "Forms/System/DebugChangeForms.lean"
lean_module_source = module_renderer("encode_mask", "encode_inj", "encode_onto", "body", "finish", "undefinedExit")
PRELUDE = """
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Kit.EodCases
import IsaWitness.Std.UserView.EffectsAuto

/-! Debug-change instructions retain the halted-state check before end of decode. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System

namespace DebugChange

private def undefinedExit : Prog := .raise (fun _ => .Error_Undefined ())

private def finish (target : BitVec 2) : Prog :=
  .call (fun _ => .debug (.changeState target)) (fun _ => .done)

def body (target : BitVec 2) (bti : Bool) : Prog :=
  .test (fun s => haltedAt s.regs)
    (EodCases.eodW bti (finish target))
    (EodCases.eodW bti undefinedExit)

theorem body_reads (target : BitVec 2) (bti : Bool) : (body target bti).Reads BtiStep.btiReads := by
  refine .test ?_ (EodCases.eodW_reads (fun _ h => h) bti (.call (fun _ _ _ => rfl) (fun _ => .done)))
    (EodCases.eodW_reads (fun _ h => h) bti (.raise (fun _ _ _ => rfl)))
  intro s t agree
  have he := congrArg (Register._EDSCR.get) (agree (.bBitVec_32 ._EDSCR) (by decide))
  have hm := congrArg (Register.MDCCSR_EL0.get) (agree (.bBitVec_64 .MDCCSR_EL0) (by decide))
  change Register._EDSCR.get s.regs = Register._EDSCR.get t.regs at he
  change Register.MDCCSR_EL0.get s.regs = Register.MDCCSR_EL0.get t.regs at hm
  simp only [haltedAt, he, hm]

theorem finish_run (target : BitVec 2) (s : State) : (finish target).run s = DCPSInstruction target s := by
  simp only [finish, Prog.run_call, Prog.run_done, Call.run, DebugOp.run]
  cases h : DCPSInstruction target s <;> rfl

end DebugChange
"""


def emit(level):
    name = f"Dcps{level}"
    form = f"dcps{level}_aarch64_instrs_system_exceptions_debug_exception"
    decoder = f"decode_{form}"
    mask, value, see = inventory(form)
    fields = (IMM16,)
    args = ((0, 2, None), (5, 16, "imm16"))
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{register_binding(decoder, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private def body (bti : Bool) (_ : Fields) : Prog := DebugChange.body {level}#2 bti

private theorem fullDecodeEq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  change {decoder} {level}#2 x.imm16 pre = (body bti x).run pre
  cases h : haltedAt pre.regs
  · simp only [{decoder}, halted_run, h, bind, EStateM.bind, BitVec.reduceBEq, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, body, DebugChange.body, Prog.run_test]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) DebugChange.undefinedExit pre hb
      ready.aarch64 ready.aa64el0 rfl
  · simp only [{decoder}, halted_run, h, bind, EStateM.bind, BitVec.reduceBEq, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, body, DebugChange.body, Prog.run_test]
    exact EodCases.eod_bind bti (DCPSInstruction {level}#2) (DebugChange.finish {level}#2) pre hb
      ready.aarch64 ready.aa64el0 (DebugChange.finish_run {level}#2 pre).symm

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec body [] BtiStep.btiReads (fun b _ => DebugChange.body_reads {level}#2 b)
    encode encode_mask encode_inj (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .debug]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec
#print axioms fullStep

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = lean_module_source(
        HEADER + PRELUDE + "".join(emit(level) for level in (1, 2, 3))
        + "\nend IsaWitness.Std.Forms.System\n"
    )
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
