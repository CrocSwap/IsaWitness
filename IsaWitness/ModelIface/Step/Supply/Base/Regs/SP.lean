/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import Sail.ConcurrencyInterfaceV1
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Base.Regs.SP
set_option autoImplicit false
theorem sp_set_el0 (v : BitVec 64) (s : State) (el0 : s.regs.PSTATE.EL = 0#2) :
    SP_set v s = .ok () { s with regs := { s.regs with SP_EL0 := v } } := by
  unfold SP_set
  by_cases h : s.regs.PSTATE.SP = 0#1 <;>
    simp [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE,
          Register.SP_EL0, h, el0, EL0]

end IsaWitness.ModelIface.Step.Supply.Base.Regs.SP

namespace IsaWitness.Std.Regs
export IsaWitness.ModelIface.Step.Supply.Base.Regs.SP (sp_set_el0)
end IsaWitness.Std.Regs
