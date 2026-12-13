/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import Sail.ConcurrencyInterfaceV1

@[expose] public noncomputable section

/-! The stack pointer at EL0: `SP_read` returns `SP_EL0` and `SP_set` writes it, whatever PSTATE.SP
  selects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Regs
set_option autoImplicit false


theorem sp_read_el0 (s : State) (el0 : s.regs.PSTATE.EL = 0#2) : SP_read () s = .ok s.regs.SP_EL0 s
    := by
  unfold SP_read
  by_cases h : s.regs.PSTATE.SP = 0#1 <;>
    simp [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, Register.SP_EL0, h, el0, EL0]

theorem sp_set_el0 (v : BitVec 64) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    SP_set v s = .ok () { s with regs := { s.regs with SP_EL0 := v } } := by
  unfold SP_set
  by_cases h : s.regs.PSTATE.SP = 0#1 <;>
    simp [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE,
        Register.SP_EL0, h, el0, EL0]

end IsaWitness.Std.Regs
