/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.Address
public import IsaWitness.Std.Forms.Branch.ImmediateDecode
public import IsaWitness.Std.Forms.Branch.B.Defs
import all IsaWitness.Std.Forms.Branch.B.Defs

@[expose] public section

/-! Exact A64 direct immediate branch. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.Forms.Branch.B

set_option autoImplicit false
set_option maxRecDepth 2048

def exec : BtiStep.ExecSpec (BitVec 26) where
  prog := program
  reads
  prog_reads := by
    intro imm
    apply Prog.Reads.peek
    · intro r r' h
      exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (agree_PC h (by decide))
    · intro addr
      exact branchProg_reads (fun l hl => List.mem_append_right _ hl) addr _ _
  bti_reads := fun _ hl => List.mem_append_left _ hl

theorem exec_eq : ReadyBtiStep.ExecEq body exec := by
  intro imm s cfg
  change body imm s = (program imm).run s
  rw [program, Prog.run_peek, branchProg_run _ _ _ _ cfg]
  rfl

theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ imm pc s ready
  rw [(bindingB imm).dispatch real pc s (BtiStep.ready_see form s ready)]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode (immediate_mask false) (immediate_injective false)
    (fun word h _ => immediate_onto false word h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

#isaw_lint spec

end IsaWitness.Std.Forms.Branch.B
