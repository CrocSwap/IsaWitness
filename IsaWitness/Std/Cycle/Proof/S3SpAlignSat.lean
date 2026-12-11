/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SpAlign
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-! Satisfiability of `spAlignmentFault_entry`'s hypotheses on the pilot reference state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Satisfiability of the hypotheses of `spAlignmentFault_entry`. -/
theorem spAlignmentFault_entry_sat :
    ∃ s : State, CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧ KernelMaintainedCfg s.regs ∧
      Register.__ThisInstrEnc.get s.regs = .__A64 := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  exact ⟨witState witMemMapped, (cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩,
    witRegs_syncCfg, witRegs_kernelCfg, rfl⟩

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨s, phase, controls, kernel, a64⟩ := spAlignmentFault_entry_sat
  have _ := spAlignmentFault_entry s phase controls kernel a64
  trivial

end


end IsaWitness.Std.Cycle.Proof
