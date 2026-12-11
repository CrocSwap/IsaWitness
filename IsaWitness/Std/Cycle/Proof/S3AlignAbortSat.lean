/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3AlignAbort
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-! Satisfiability of `alignmentAbort_entry`'s hypotheses on the pilot reference state: a real alignment-abort
call that takes an exception (via `alignmentAbort_live`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Satisfiability of the hypotheses of `alignmentAbort_entry`. -/
theorem alignmentAbort_entry_sat :
    ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (tE : State),
      CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧ KernelMaintainedCfg s.regs ∧
      Register.ShouldAdvanceIT.get s.regs = false ∧ acc.ls64 = false ∧
      (acc.acctype == .AccessType_IFETCH) = false ∧
      (Exc.alignmentAbort va acc).run s = .error (.User (.Error_ExceptionTaken ())) tE := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have phase : CycleExecReady (witState witMemMapped) :=
    (cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩
  let acc : AccessDescriptor := { (default : AccessDescriptor) with acctype := .AccessType_GPR, ls64 := false }
  obtain ⟨tE, hrun⟩ := alignmentAbort_live (witState witMemMapped) phase witRegs_syncCfg rfl
    0x4001#64 acc rfl rfl
  exact ⟨witState witMemMapped, 0x4001#64, acc, tE, phase, witRegs_syncCfg, witRegs_kernelCfg,
    by decide +kernel, rfl, rfl, hrun⟩

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨s, va, acc, tE, phase, controls, kernel, hIT, noLs64, data, hrun⟩ := alignmentAbort_entry_sat
  have _ := alignmentAbort_entry s phase controls kernel hIT va acc noLs64 data tE hrun
  trivial

end


end IsaWitness.Std.Cycle.Proof
