#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact EL0 HVC and SMC form witnesses."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS, IMM16
from module_header import module_renderer

OUTPUT = STD / "Forms/System/El0CallForms.lean"
lean_module_source = module_renderer("body", "encode_inj", "encode_mask", "encode_onto", "exec", "prog")

PRELUDE = """
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.El0Calls
import IsaWitness.Std.UserView.EffectsAuto

/-! Exact EL0 HVC and SMC, including SMC's unused initial Sail choices. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System
"""


def emit(name, sites):
    mnemonic = name.lower()
    form = f"{mnemonic}_aarch64_instrs_system_exceptions_runtime_{mnemonic}"
    decoder = f"decode_{form}"
    mask, value, see = inventory(form)
    fields = (IMM16,)
    args = ((5, 16, "imm16"),)
    return f"""
namespace {name}

{encoding(form, mask, value, fields)}
{register_binding(decoder, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private noncomputable def body (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_exceptions_runtime_{mnemonic} x.imm16

private def prog : Prog := BtiStep.bumps {sites} (.raise (fun _ => .Error_Undefined ()))

private def exec : BtiStep.ExecSpec Fields where
  prog _ := prog
  reads := BtiStep.btiReads
  prog_reads _ := BtiStep.bumps_reads _ _ (.raise (fun _ _ _ => rfl))
  bti_reads _ h := h

private theorem exec_eq : BtiStep.ExecEq body exec := by
  intro x s el0
  exact El0Calls.{mnemonic}_run x.imm16 s el0

theorem decode_eq : BtiStep.DecodeEq encode body {see} [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
#print axioms witness

end {name}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = HEADER + PRELUDE + emit("Hvc", "[]") + emit("Smc", "[2412, 2413]")
    source = lean_module_source(source + "\nend IsaWitness.Std.Forms.System\n")
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
