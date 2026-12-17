/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff

/-!
# `Release.TwoRun.RetOffLtb`: RET at a scope label, and `BrbeOffR` across card steps (CT0 O10)

The card's labels (`ltbLab`) keep the label invariant `True` and carry the scope in `sinv`. This
module connects them to `ret_decodeExecute_spair_off`:
* `ret_decodeExecute_spair_offS`: the RET decode step at `⟨pub, pubMem, I'⟩` for any `I'` that
  `sinv` implies (such as `fun _ => True`), when `sinv` implies `ProfOffInv`;
* `cyclePubP_filter`: every public-set condition of the RET rule except RET's own reads, for any
  filter of `cyclePubP` that keeps every non-GPR location (`ltbPub k` drops only GPRs);
* `brbeLocs`, `brbeOffR_agreeB`, `brbeOffR_frames`: `BrbeOffR` depends only on `PSTATE.EL`,
  `FeatureImpl` and `MDCR_EL3`, so a write footprint avoiding them keeps it;
* `*_writesB`, `*_writesB_ok`: the card's forms (`ADD`/`SUB`/`AND`/`BIC`/`ORN`/`ORR` shifted,
  `UBFM`) never write `PSTATE.EL` (their declared `writes` list it); with `LDP` and
  `retWritesP`, every card form's write set avoids `brbeLocs` (`card_writes_avoid_brbe`, decided).
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-! ## RET at a scope label -/

section cycle
variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

/-- `ret_decodeExecute_spair_off` at the label `⟨pub, pubMem, I'⟩` (any `I'` implied by `sinv`,
such as `fun _ => True`), when `sinv` implies `ProfOffInv`. -/
theorem ret_decodeExecute_spair_offS {pub : List Loc} {pubMem : Nat → Prop}
    {sinv : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, sinv s → ProfOffInv s.regs) (hI' : ∀ s, sinv s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, sinv s → haltedAt s.regs = false)
    (hready : ∀ s, sinv s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, sinv⟩ ⟨⟨pub, pubMem, I'⟩, sinv⟩
      ⟨⟨pub, pubMem, I'⟩, sinv⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  SPairM.mono (SLab.le_invSwap hI) (SLab.le_invSwap hI') (SLab.le_invSwap hI') (fun _ _ h => h)
    (ret_decodeExecute_spair_off hf hpc hvl hR hspe hpm hamb hhalt hready x hok herr)

end cycle

/-! ## Filters of `cyclePubP` -/

/-- A general-purpose register location. -/
def isGprLoc : Loc → Bool
  | .gpr _ => true
  | _ => false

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

/-! ## `BrbeOffR` across card steps -/

/-- The locations `BrbeOffR` reads. -/
def brbeLocs : List Loc := [.pstate .EL, .field .FeatureImpl, .bBitVec_64 .MDCR_EL3]

/-- `brbeLocs`, pinned (its body is not exposed). -/
theorem brbeLocs_eq : brbeLocs = [.pstate .EL, .field .FeatureImpl, .bBitVec_64 .MDCR_EL3] := by
  simp only [brbeLocs]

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

/-- `ADD` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def addWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data.writes.filter (· != .pstate .EL)
/-- `SUB` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def subWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data.writes.filter (· != .pstate .EL)
/-- `AND` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def andWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.And.data.writes.filter (· != .pstate .EL)
/-- `BIC` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def bicWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data.writes.filter (· != .pstate .EL)
/-- `ORN` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def ornWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data.writes.filter (· != .pstate .EL)
/-- `ORR` (shifted register) writes without `PSTATE.EL`. -/
noncomputable def orrWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.writes.filter (· != .pstate .EL)
/-- `UBFM` writes without `PSTATE.EL`. -/
noncomputable def ubfmWritesB : List Loc :=
  IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data.writes.filter (· != .pstate .EL)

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

/-- Every card form's write set (tight where the declared one lists `PSTATE.EL`) avoids
`brbeLocs`. -/
theorem card_writes_avoid_brbe :
    (∀ w ∈ addWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ subWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ andWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ bicWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ ornWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ orrWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ ubfmWritesB, ∀ l ∈ brbeLocs, w.overlaps l = false) ∧
    (∀ w ∈ IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.data.writes, ∀ l ∈ brbeLocs,
      w.overlaps l = false) ∧
    (∀ w ∈ retWritesP, ∀ l ∈ brbeLocs, w.overlaps l = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

end IsaWitness.Release.TwoRun
