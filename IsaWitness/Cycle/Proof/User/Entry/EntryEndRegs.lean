/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.UserSyncEnd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
namespace IsaWitness.Std.Release
set_option autoImplicit false

theorem entryEnd_regs [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hel : s.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
      t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧ Boundary.entryEsr t = Boundary.entryEsr s := by
  have hproj_bank := hSE.projRegs_of_syncEnd h ready.1 (fun hs => by
    have hr := ready.2 hs
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩) hel
  have helEq : t.regs.PSTATE.EL = s.regs.PSTATE.EL := h.2.1.elPreserved
  refine ⟨hproj_bank.1, hproj_bank.2, helEq, ?_⟩
  unfold Boundary.entryEsr
  rw [hproj_bank.2, helEq]

theorem syncEnd_keeps_esr [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hel : s.regs.PSTATE.EL ≠ 0#2) :
    t.regs.bank_BitVec_64 .ESR_EL1 = s.regs.bank_BitVec_64 .ESR_EL1 ∧
      t.regs.bank_BitVec_64 .ESR_EL2 = s.regs.bank_BitVec_64 .ESR_EL2 := by
  have hb := (entryEnd_regs h ready hel).2.1
  exact ⟨congrFun hb _, congrFun hb _⟩

theorem syncEnd_keeps_entryEsr [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hel : s.regs.PSTATE.EL ≠ 0#2) :
    Boundary.entryEsr t = Boundary.entryEsr s :=
  (entryEnd_regs h ready hel).2.2.2

theorem entryEnd_regs_at [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s t : State} {el : BitVec 2} (h : SyncEnd s t) (ready : CycleEpilogueReady s)
    (hs : s.regs.PSTATE.EL = el) (hel : el = 1#2 ∨ el = 2#2 ∨ el = 3#2) :
    projRegs t = projRegs s ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
      t.regs.PSTATE.EL = el ∧ Boundary.entryEsr t = Boundary.entryEsr s := by
  have h0 : s.regs.PSTATE.EL ≠ 0#2 := by
    rw [hs]; rcases hel with rfl | rfl | rfl <;> decide
  obtain ⟨a, b, c, d⟩ := entryEnd_regs h ready h0
  exact ⟨a, b, c.trans hs, d⟩

end IsaWitness.Std.Release
