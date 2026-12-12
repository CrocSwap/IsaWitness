/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3TakenFp

/-! # D381/A40 FormGapCtx: the gap context and starting invariant for the actual form

`formGapCtx`: at the census footprint `W = censusWritesFp d.witness`, the gap context holds at the execute state `sX`,
and the actual form start `r` satisfies `ExecInvP W sX r`. With no SEE retry `r = sX`. After a retry, the shadow
form's `See` raise kept `ExecInvW [SEE] sX r`; `SEE ∈ W` widens it, and `SEE` is outside `userLocs`.
`formGapCtx_direct`: with no retry, `GapCtx W r` itself holds. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- **FormGapCtx, direct case.** -/
theorem formGapCtx_direct {real : Type} [SailReal real] {inv : InventoryWitnesses} {s sF sX r : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (direct : classify inv w = some d ∧ r = sX) :
    GapCtx (censusWritesFp d.witness) r := by
  obtain ⟨-, rfl⟩ := direct
  exact gapCtx_of_run H reach (censusWritesNC d.witness) d.witness.effects.calls (fun l hl => censusWritesNC_gap hl)

/-- **FormGapCtx.** -/
theorem formGapCtx {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s sF sX r : State} {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs) :
    GapCtx (censusWritesFp d.witness) sX ∧ ExecInvP (censusWritesFp d.witness) sX r := by
  refine ⟨gapCtx_of_run H reach (censusWritesNC d.witness) d.witness.effects.calls
    (fun l hl => censusWritesNC_gap hl), ?_⟩
  have hi : ExecInv sX sX := (reachExec_execInv_base H.toS3HypBase reach).1
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, cl, hc, ctx, he, hs, _⟩
  · exact execInvP_start ⟨hi, Exception.restore_self _ _⟩
  · have hw : ExecInvW [.bInt .SEE] sX r := S3SeeRetryFinal.seeRetryInv_of_link H.invCanon
      (fun f wf h => S3PartTakenCensusV2.drawsSafe_fullInventory_free f wf (H.invCanon _ _ h)) cl hc ctx he hs hi
    have canon := H.invCanon _ _ d.inInv
    have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
    have hd : (censusWritesFp d.witness).Pairwise Exception.Disj := cen.1.2.2.2.1
    have hR : Footprint.restore [.bInt .SEE] sX.regs r.regs = sX.regs := hw.2
    have hsub : ∀ l ∈ [Loc.bInt .SEE], l ∈ censusWritesFp d.witness := by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      exact List.mem_insert_self
    refine ⟨⟨hw.1, restore_mono_dup [.bInt .SEE] _ hsub hd sX.regs r.regs hR⟩, ?_⟩
    have dis : ∀ k ∈ userLocs, ∀ l ∈ [Loc.bInt .SEE], UserView.LocAlg.overlap k l = false := by decide +kernel
    intro k hk
    have h1 : k.copy r.regs sX.regs = sX.regs := by
      calc k.copy r.regs sX.regs = k.copy r.regs (Footprint.restore [.bInt .SEE] sX.regs r.regs) := by rw [hR]
        _ = Footprint.restore [.bInt .SEE] sX.regs (k.copy r.regs r.regs) :=
          UserView.LocAlg.copy_restore_comm (dis k hk) _ _ _
        _ = sX.regs := by rw [UserView.LocAlg.copy_self, hR]
    exact UserView.LocAlg.agreeAt_symm h1

end
end IsaWitness.Std.Cycle.Proof
