/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SvcCallEsr
public import IsaWitness.Std.Release.Premises.SvcSyncEndEsr

/-! # D381/A40 SvcCycleSyndrome: SVC writes class 0x15 and the epilogue keeps it

`svc_call_esr` (the call writes class `0x15` at `ESR_el`) composed with `syncEnd_keeps_bank` (the cycle
epilogue keeps the banked registers and the level). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **SvcCycleSyndrome.** -/
theorem svc_cycle_syndrome (imm : BitVec 16) (s : State) (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs) (hA64 : ThisInstrA64 s.regs) :
    ∃ (t : State) (el : BitVec 2),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧ t.regs.PSTATE.EL = el ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x15 ∧
      ∀ t' : State, SyncEnd t t' →
        t'.regs.PSTATE.EL = el ∧ Release.Boundary.entryEsr t' = Release.Boundary.entryEsr t ∧
        t'.regs.bank_BitVec_64 (esrOf el) = t.regs.bank_BitVec_64 (esrOf el) ∧
        ((Release.Boundary.entryEsr t').toNat >>> 26) % 64 = 0x15 := by
  obtain ⟨t, el, herr, hEp, hLevels, hEL, -, hec⟩ := svc_call_esr imm s hExec hSync hA64
  refine ⟨t, el, herr, hEp, hLevels, hEL, hec, fun t' hEnd => ?_⟩
  obtain ⟨hb, hel'⟩ := Release.syncEnd_keeps_bank hEnd hEp
  have he := Release.syncEnd_keeps_entryEsr hEnd hEp
  exact ⟨hel'.trans hEL, he, congrFun hb _, he ▸ hec⟩

end
end IsaWitness.Std.Cycle.Proof
