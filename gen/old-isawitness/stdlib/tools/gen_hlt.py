#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact HLT form witness."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS, IMM16
from module_header import module_renderer

OUTPUT = STD / "Forms/System/Hlt.lean"
FORM = "hlt_aarch64_instrs_system_exceptions_debug_halt"
lean_module_source = module_renderer("encode_inj", "encode_mask", "encode_onto", "body")


def generate():
    fields = (IMM16,)
    args = ((5, 16, "imm16"),)
    mask, value, see = inventory(FORM)
    return lean_module_source(f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.HaltControl
import IsaWitness.Std.UserView.EffectsAuto

/-! HLT retains the exact debug permission checks, choice advances, and BTI compatibility write. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.Hlt

{encoding(FORM, mask, value, fields)}
{register_binding("decode_" + FORM, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private def body (bti : Bool) (_ : Fields) : Prog := HaltControl.prog bti

private theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  exact HaltControl.prog_run bti x.imm16 pre ready.el0 ready.noAArch32Above
    ready.securityEncoding hb ready.aarch64 ready.aa64el0

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] HaltControl.reads (fun b _ => HaltControl.prog_reads b)
    encode encode_mask encode_inj (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE, .field .BTypeCompatible]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .debug]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
end IsaWitness.Std.Forms.System.Hlt
""")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = generate()
    if args.check:
        assert args.output.read_text() == source, args.output
    else:
        args.output.write_text(source)


if __name__ == "__main__":
    main()
