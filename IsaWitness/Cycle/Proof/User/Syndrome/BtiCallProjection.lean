/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.UndefinedProjection
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection
public import IsaWitness.Cycle.Proof.User.RegisterProjection
public import IsaWitness.ModelIface.Step.Interface.UserBti

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

theorem btiCall_projection
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [hB : IsaWitness.ModelIface.Step.UserBti.Facts]
    {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : Faults.ExecInvP W sX s) (va : BitVec 52) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Call.exc (.branchTargetException va)).run s) := by
  have hw := h.1.1.1
  have frame := hw.2.1
  have user := hw.1.1.user
  obtain ⟨el, rec, entry, t, lvl, ty, same, ctx, quiet, take, run, ht, hr, _, _, spe, ss⟩ :=
    hB.bti_take va s hw.1 frame.1.1 frame.1.2.1 frame.2 hw.2.2.2.1
  have receipt := hRT.receipt_transport_nil el rec s.regs._PC 0 lvl s entry t
    user.aarch64 same.1 same.2.1 same.2.2.1 hr
  have he : ExceptionOutcomeFrom [] .otherSync s t := by
    exact ⟨el, rec, s.regs._PC, 0, lvl.elim .inl (fun h => .inr (.inl h)),
      by rw [ty]; rfl, ht, receipt, fun h => by rw [ty] at h; cases h⟩
  change (Call.exc (.branchTargetException va)).run s = _ at run
  refine runOK2P_of_taken run fun _ => ⟨⟨spe, ss⟩, Eq.trans ?_ (Faults.projRegs_of_execInvP h)⟩
  refine projRegs_of_retryEntry user.el0 user.aarch64 he rfl ?_ ?_
  · intro i
    rw [hV.low el rec s.regs._PC 0 entry ctx quiet _ t take i, same.1]
  · obtain ⟨q, d, -, hret, -⟩ := hr
    rw [ht, hret]

end IsaWitness.Cycle.Proof.User.Syndrome
