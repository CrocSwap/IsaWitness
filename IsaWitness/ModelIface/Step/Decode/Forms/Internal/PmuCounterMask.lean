/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SysTable

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The live source returns a bounded accessible event-counter count, including the constrained
  draw. -/
theorem accessibleEventCounters_el0_returns (s : State) (user : Debug.UserCtx s) :
    ∃ count t, AArch64_GetNumEventCountersAccessible () s = .ok count t ∧
      t.regs = s.regs ∧ 0 ≤ count ∧ count ≤ 31 := by
  obtain ⟨count, ran, bounds⟩ := pmuAccessible s user.el0 user.noAArch32Above user.aa64el0
    user.pmuCounters
  exact ⟨count, _, ran, skipState_regs _ _, bounds⟩

/-- The unconditional system-register PMU mask lookup returns without modifying registers. -/
theorem pmuCounterMask_el0_returns (s : State) (user : Debug.UserCtx s) :
    ∃ mask t, PMUCounterMask () s = .ok mask t ∧ t.regs = s.regs := by
  obtain ⟨mask, ran⟩ := pmuMask_run s user.el0 user.aarch64 user.noAArch32Above user.aa64el0
    user.pmuCounters
  exact ⟨mask, _, ran, skipState_regs _ _⟩

end IsaWitness.Std.UserView.Decode
end
