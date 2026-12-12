#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the ISB decoder and step witness."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD, encoding, inventory, register_binding
from gen_system_forms import BRANCH_EXC_SYS
from module_header import module_renderer

OUTPUT = STD / "Forms/System/Isb.lean"
FORM = "isb_aarch64_instrs_system_barriers_isb"
lean_module_source = module_renderer("encode_inj", "encode_mask", "encode_onto", "exec")


def generate():
    fields = (Field("crm", 8, 4),)
    args = ((5, 2, None), (8, 4, "crm"))
    mask, value, see = inventory(FORM)
    return lean_module_source(f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.IsbBody
import IsaWitness.Std.UserView.EffectsAuto

/-! The ISB event precedes the independent BRBE and SPE profiling operations. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.Isb

{encoding(FORM, mask, value, fields)}
{register_binding("decode_" + FORM, see, mask, value, fields, args, dispatcher_source=BRANCH_EXC_SYS)}
private noncomputable def model (_ : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_barriers_isb ()

private def exec : BtiStep.ExecSpec Fields where
  prog _ := IsbBody.prog
  reads := IsbBody.reads
  prog_reads _ := IsbBody.prog_reads
  bti_reads _ h := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private theorem exec_eq : BtiStep.ExecEq model exec := by
  intro _ s _
  exact (IsbBody.prog_run s).symm

private theorem decode_eq : BtiStep.DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier, .profile]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
#print axioms step
end IsaWitness.Std.Forms.System.Isb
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
