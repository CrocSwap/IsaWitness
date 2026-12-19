/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserBtiCallProjection
public import IsaWitness.ModelIface.Step.Interface.UserSyncEnd
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

open IsaWitness.Cycle.Proof.User
namespace IsaWitness.Release.Export.UserEntry
set_option autoImplicit false

theorem btiEntry_projection
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hB : IsaWitness.ModelIface.Step.UserBti.Facts]
    [hSE : IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {x s : State} (h : ExecW x s) (va : BitVec 52) :
    ∃ t, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ ExceptionOutcome .otherSync s t ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧ projRegs t = projRegs s ∧
      ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have frame := h.2.1
  have user := h.1.1.user
  obtain ⟨el, rec, entry, t, lvl, ty, same, ctx, quiet, take, run, ht, hr, _, _, spe, ss⟩ :=
    hB.bti_take va s h.1 frame.1.1 frame.1.2.1 frame.2 h.2.2.2.1
  have receipt := hRT.receipt_transport_nil el rec s.regs._PC 0 lvl s entry t
    user.aarch64 same.1 same.2.1 same.2.2.1 hr
  have he : ExceptionOutcomeFrom [] .otherSync s t := by
    exact ⟨el, rec, s.regs._PC, 0, lvl.elim .inl (fun h => .inr (.inl h)),
      by rw [ty]; rfl, ht, receipt, fun h => by rw [ty] at h; cases h⟩
  have saved : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC := by
    obtain ⟨_, _, _, ret, _⟩ := hr
    rw [ht, ret]
  have proj := projRegs_of_retryEntry user.el0 user.aarch64 he rfl
    (fun i => by rw [hV.low el rec s.regs._PC 0 entry ctx quiet _ t take i, same.1]) saved
  have nz : t.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases lvl with rfl | rfl <;> decide
  refine ⟨t, run, ⟨spe, ss⟩, ?_, saved, proj, fun u sync =>
    (hSE.projRegs_of_syncEnd sync spe ss nz).1.trans proj⟩
  exact ⟨el, rec, s.regs._PC, 0, lvl, by rw [ty]; rfl, ht,
    by simpa only [List.append_nil] using receipt, fun h => by rw [ty] at h; cases h⟩

end IsaWitness.Release.Export.UserEntry
