/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff
public import IsaWitness.Release.TwoRun.BranchFrameDefs

/-! Public register filtering and preservation of disabled branch recording. -/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-- The RET rule's public-set conditions (all but RET's reads) for any filter of `cyclePubP`
keeping every non-GPR location. -/
theorem cyclePubP_filter (f : Loc → Bool) (hk : ∀ l, isGprLoc l = false → f l = true) :
    (∀ l ∈ speReads, l ∈ cyclePubP.filter f) ∧
    Loc.bBitVec_64 .PMSIDR_EL1 ∈ cyclePubP.filter f ∧
    (∀ l ∈ cyclePubP.filter f, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    (∀ l ∈ cyclePubP.filter f, isVlow l = false) ∧
    Loc.field .FeatureImpl ∈ cyclePubP.filter f ∧ Loc.field ._PC ∈ cyclePubP.filter f := by
  obtain ⟨-, -, hamb, -, -, hvl, -, -, -, -, -, hspe, hpm⟩ := cyclePubP_joint
  have hng : ∀ l ∈ speReads, isGprLoc l = false := by decide
  have hfi : Loc.field .FeatureImpl ∈ cyclePubP := by decide
  have hpc : Loc.field ._PC ∈ cyclePubP := by decide
  refine ⟨fun l hl => List.mem_filter.2 ⟨hspe l hl, hk l (hng l hl)⟩,
    List.mem_filter.2 ⟨hpm, hk _ rfl⟩, fun l hl => hamb l (List.mem_filter.1 hl).1,
    fun l hl => hvl l (List.mem_filter.1 hl).1, List.mem_filter.2 ⟨hfi, hk _ rfl⟩,
    List.mem_filter.2 ⟨hpc, hk _ rfl⟩⟩

/-- `BrbeOffR` depends only on `brbeLocs`. -/
theorem brbeOffR_agreeB {r r' : Regs} (h : BrbeOffR r) (hag : Agree brbeLocs r r') :
    BrbeOffR r' := by
  obtain ⟨h0, h32, h3, hoff⟩ := h
  have hfi : r.FeatureImpl = r'.FeatureImpl := by
    have e := congrArg (fun q : Regs => q.FeatureImpl) (hag (Loc.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using e
  have hf : ∀ f, featureAt r f = featureAt r' f := IsaWitness.Std.featureAt_congr hfi
  have hel : r.PSTATE.EL = r'.PSTATE.EL :=
    IsaWitness.Std.SimdAccess.agree_pstateField hag .EL (by decide)
  have hm : r.bank_BitVec_64 .MDCR_EL3 = r'.bank_BitVec_64 .MDCR_EL3 :=
    IsaWitness.Std.agree_b64 hag .MDCR_EL3 (by decide)
  refine ⟨hel ▸ h0, hf _ ▸ h32, ?_, ?_⟩
  · simpa only [IsaWitness.Std.Regime.haveEL, hf] using h3
  · show _get_MDCR_EL3_Type_SBRBE (r'.bank_BitVec_64 .MDCR_EL3) = 0#2
    rw [← hm]; exact hoff

/-- A register write whose footprint avoids `brbeLocs` keeps `BrbeOffR`. -/
theorem brbeOffR_frames [A : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hs : ∀ w ∈ fp, ∀ l ∈ brbeLocs, w.overlaps l = false) {r : Regs} (h : BrbeOffR r) :
    BrbeOffR (g r) :=
  brbeOffR_agreeB h fun l hl =>
    A.agree_of_frames fr (fun w hw => hs w hw l hl) r l (List.mem_singleton_self l)

theorem addWritesB_ok :
    IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data.AllProgs (·.Writes addWritesB) := by
  unfold addWritesB; wk_walk
theorem subWritesB_ok :
    IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data.AllProgs (·.Writes subWritesB) := by
  unfold subWritesB; wk_walk
theorem andWritesB_ok :
    IsaWitness.Forms.Impl.Forms.LogicalShift.And.data.AllProgs (·.Writes andWritesB) := by
  unfold andWritesB; wk_walk
theorem bicWritesB_ok :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data.AllProgs (·.Writes bicWritesB) := by
  unfold bicWritesB; wk_walk
theorem ornWritesB_ok :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data.AllProgs (·.Writes ornWritesB) := by
  unfold ornWritesB; wk_walk
theorem orrWritesB_ok :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.AllProgs (·.Writes orrWritesB) := by
  unfold orrWritesB; wk_walk
theorem ubfmWritesB_ok :
    IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data.AllProgs (·.Writes ubfmWritesB) := by
  unfold ubfmWritesB; wk_walk

end IsaWitness.Release.TwoRun
