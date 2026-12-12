#!/usr/bin/env python3
# Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
"""Generate the exact SYSL dispatcher and typed system-call witness."""

from argparse import ArgumentParser
from pathlib import Path

from gen_reg_data import Field, HEADER, STD
from gen_system_complete import ENCODING_HELPERS, full_witness, witness_section
from gen_system_immediate import emit_binding
from module_header import module_renderer

OUTPUT = STD / "Forms/System/Sysl.lean"
FORM = "sysl_aarch64_instrs_system_sysops"
lean_module_source = module_renderer(*ENCODING_HELPERS)


def generate():
    fields = (Field("rt", 0, 5), Field("op2", 5, 3), Field("crm", 8, 4),
              Field("crn", 12, 4), Field("op1", 16, 3))
    decoder = tuple((field.low, field.width, field.name) for field in fields) + ((21, 1, None),)
    prelude = f"""{HEADER}
import IsaWitness.Std.Decode.FixedBits
import IsaWitness.Std.Forms.System.Core
import IsaWitness.Std.UserView.EffectsAuto
import IsaWitness.Std.Kit.EodCases

/-! Exact SYSL access check and dispatch. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System.Sysl

{emit_binding(FORM, fields, decoder)}
noncomputable def access (x : Fields) : SailM Unit :=
  AArch64_CheckSystemAccess 1#2 x.op1 x.crn x.crm x.op2 x.rt 1#1

noncomputable def execute (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_sysops true x.crm.toNat x.crn.toNat 1 x.op1.toNat x.op2.toNat x.rt.toNat

noncomputable def body (x : Fields) : SailM Unit :=
  access x >>= fun _ => execute x

theorem decode_eq : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  simp only [body, access, execute, decode_{FORM}, bind_assoc]
  rfl

end IsaWitness.Std.Forms.System.Sysl
"""
    witness = full_witness(".accessCheck 1#2 x.op1 x.crn x.crm x.op2 x.rt 1#1",
                           ".instrR 1 x.op1.toNat x.crn.toNat x.crm.toNat x.op2.toNat x.rt.toNat",
                           "rw [decode_eq real x pc s (BtiStep.ready_see form s ready)]\n  unfold body")
    return lean_module_source(prelude + witness_section(("Sysl", witness)))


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
