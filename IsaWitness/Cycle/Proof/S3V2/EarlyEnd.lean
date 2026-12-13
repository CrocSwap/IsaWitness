/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

private theorem exec_to_end' {s : State} (entry : CycleExecReady s) : CycleEpilogueReady s := by
  have h := entry.1
  have cfg := entry.2
  refine ⟨h.off.speIdle, fun _ => ?_⟩
  refine ⟨cfg.1, cfg.2.1, cfg.2.2, h.user.noAArch32Above, h.user.aa64el0, ?_, h.off.mdscr.1⟩
  rw [h.user.el0]
  exact fun disabled => False.elim (el2_ne disabled.symm)

/-- D903: closes `S3V2Top.Leaves.earlyEndDone_of_execW` (v10 `S3EarlyEnd`). -/
theorem earlyEndDone_of_execW [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.earlyEndDone_of_execW := by
  intro sX u h
  obtain ⟨hCER, hFrame, hKmc, hIT, _, _⟩ := h
  have hel0 : u.regs.PSTATE.EL = 0#2 := hCER.1.user.el0
  have hEp : CycleEpilogueReady u := exec_to_end' hCER
  have hA64 : Register.__ThisInstrEnc.get u.regs = .__A64 := hFrame.2
  obtain ⟨t, hSyncEnd, hEdEq⟩ := hSE.syncEnd_of_epilogueReady u hEp.1 hEp.2 hIT (Or.inl hA64)
  have hEdU : EdscrOk u := by
    unfold EdscrOk
    rcases hKmc.edscrNonDebug with h1 | h1 <;> simp only [Atom.holds, beq_iff_eq] at h1
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
    · show (u.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _; rw [h1]; decide
  have hEdT : EdscrOk t := by
    unfold EdscrOk at hEdU ⊢
    rw [hEdEq]
    exact hEdU
  have hFinalEL : t.regs.PSTATE.EL = 0#2 := hSyncEnd.2.1.elPreserved.trans hel0
  exact ⟨hel0, t, hSyncEnd.1, hSyncEnd.2.1, hFinalEL, hEdT⟩

end IsaWitness.Std.Cycle.Proof.S3V2Surge
