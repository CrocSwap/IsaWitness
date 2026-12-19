/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.EntryProjection
public import IsaWitness.Cycle.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Proof.User.Entry.OtherCycleSyndrome

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
namespace IsaWitness.Cycle.Proof.User.Entry
set_option autoImplicit false

theorem projRegs_of_retryEntry_end [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {extra : Footprint} {cls : ExceptionClass} {s u t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (h : ExceptionOutcomeFrom extra cls s u) (hx : extra.all entryInert = true)
    (hv : ∀ i : Fin 32, (u.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : u.regs.bank_BitVec_64 (elrOf u.regs.PSTATE.EL) = s.regs._PC)
    (hEnd : SyncEnd u t) (ready : CycleEpilogueReady u) (hel : u.regs.PSTATE.EL ≠ 0#2) :
    projRegs t = projRegs s ∧ Boundary.entryEsr t = Boundary.entryEsr u := by
  have h1 := projRegs_of_retryEntry hs ha h hx hv helr
  obtain ⟨h2, _, _, hEsr⟩ := entryEnd_regs hEnd ready hel
  exact ⟨h2.trans h1, hEsr⟩

theorem projRegs_of_svc_end [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s before u t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (same : Drive.Same s before) (h : ExceptionOutcome .svc before u)
    (hv : ∀ i : Fin 32, (u.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : u.regs.bank_BitVec_64 (elrOf u.regs.PSTATE.EL) = s.regs._PC + 4#64)
    (hEnd : SyncEnd u t) (ready : CycleEpilogueReady u) (hel : u.regs.PSTATE.EL ≠ 0#2) :
    { projRegs t with pc := (projRegs t).pc - 4#64 } = projRegs s ∧
    Boundary.entryEsr t = Boundary.entryEsr u := by
  have h1 := projRegs_of_svc hs ha same h hv helr
  obtain ⟨h2, _, _, hEsr⟩ := entryEnd_regs hEnd ready hel
  rw [h2]
  exact ⟨h1, hEsr⟩

theorem entryOffset_of_svc_end [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s before u t : State}
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1)
    (same : Drive.Same s before) (h : ExceptionOutcome .svc before u)
    (hv : ∀ i : Fin 32, (u.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : u.regs.bank_BitVec_64 (elrOf u.regs.PSTATE.EL) = s.regs._PC + 4#64)
    (hEnd : SyncEnd u t) (ready : CycleEpilogueReady u) (hel : u.regs.PSTATE.EL ≠ 0#2)
    (hEc : ((Boundary.entryEsr u).toNat >>> 26) % 64 = 21)
    (hSvc : Boundary.cycleSvcWord s ≠ none) :
    EntryOffset s t ∧ EntryHostPC s t := by
  obtain ⟨hProj, hEsr⟩ := projRegs_of_svc_end hs ha same h hv helr hEnd ready hel
  refine ⟨⟨4#64, .inr rfl, hProj, fun _ => ⟨by rw [hEsr]; exact hEc, hSvc⟩⟩, ?_⟩
  intro _ _ _
  exact congrArg UserRegs.pc hProj

end IsaWitness.Cycle.Proof.User.Entry
