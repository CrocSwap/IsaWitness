/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls

/-!
# ELR at the SVC entry (pipeline D367 entry subpiece, burn-5)

`callSupervisor_call_takenElr`: from `callSupervisor_call_taken`, the actual `AArch64_CallSupervisor` entry sets
`ELR_ELx = s.regs._PC + 4` (the preferred return address of SVC). New file; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem callSupervisor_call_takenElr (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs) (hA64 : ThisInstrA64 s.regs) :
    ∃ (t before : State),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ Drive.Same s before ∧ ExceptionOutcome .svc before t ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC + 4 := by
  obtain ⟨t, before, el, rec, hrun, hEp, same, hLevels, -, hR, hOut⟩ := callSupervisor_call_taken imm s hExec hSync hA64
  obtain ⟨q, d, _, helr, _, hps, _⟩ := hR
  have hEL : t.regs.PSTATE.EL = el := by
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨t, before, hrun, hEp, same, hOut, by rw [hEL]; exact helr⟩

end

end IsaWitness.Std.Cycle.Proof
