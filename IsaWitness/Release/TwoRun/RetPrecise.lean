/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff

/-!
# `Release.TwoRun.RetPrecise`: RET's decode pair from its instance read set

`sret_decode_pair_off` asks the whole form read set `RET.data.reads` to be public. That set is a
form-level over-approximation: it holds the BTI test's reads (`BtiStep.btiReads`, with `_EDSCR`,
which is in `CycleAmbient`), every GPR, and the GCS gate registers. So no public set meets both
it and `pub ⟂ CycleAmbient`, and the rule cannot be used.

This file pairs RET from what one instance reads at `ProfOffInv` instead:
* the BTI test is false in both runs (`NoBti`, from `ProfInv`), as in `pair_btiCases`;
* the target GPR `Rn` (public when `Rn < 31`);
* the GCS gate is off in both runs (`FEAT_GCS = false`, from `ProfInv`), so the push sites are
  empty and the pop branch is not taken;
* the branch tail reads only `Forms.Branch.branchReads`.
The premises are those of `sret_decode_pair_off` with `hR` replaced by `hrn` and `hbr`.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

namespace RetPrecise
variable {er : Event → Event}

/-- RET's tail reads only the branch registers. -/
theorem tail_reads (target : BitVec 64) :
    (Impl.Forms.Branch.Return.tail target).Reads Impl.Forms.Branch.branchReads := by
  apply Prog.Reads.setRegs
  · intro s t r r' _ _ l hm
    simp only [List.mem_singleton] at hm
    subst l
    rfl
  · exact Impl.Forms.Branch.branchProg_reads (fun _ h => h) target _ _

theorem tail_frames (target : BitVec 64) : (Impl.Forms.Branch.Return.tail target).FramesOK := by
  fk_walk

theorem tail_writes (target : BitVec 64) :
    (Impl.Forms.Branch.Return.tail target).Writes retWritesP := by
  unfold retWritesP
  wk_walk

/-- The GCS push sites are empty with `FEAT_GCS` off. -/
theorem gcsPushSites_off {r : Regs} (h : featureAt r .FEAT_GCS = false) :
    Impl.Forms.Branch.gcsPushSites r = [] := by
  simp [Impl.Forms.Branch.gcsPushSites, Impl.Forms.Branch.gcsSelected, h]

section pair
variable [A : Facts] {L : Lab} (hI : ∀ r, L.inv r → ProfInv r)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ retWritesP, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : BranchProfilePair er L)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ L.pub)
include hI hclosed hinv hcall hbr

/-- RET's target check, the GCS gate off in both runs. -/
theorem targetCheck_pair (target : BitVec 64) :
    ProgPair er L L L (Impl.Forms.Branch.Return.targetCheck target)
      (Impl.Forms.Branch.Return.targetCheck target) :=
  pair_skip (fun s s' h => by
      rw [gcsPushSites_off (hI _ h.inv).2, gcsPushSites_off (hI _ h.inv').2])
    (pair_test_false (fun s h => gcsPushAt_off (hI _ h).2)
      (fun s h => gcsPushAt_off (hI _ h).2)
      (pair_quietPB hbr hclosed hinv hcall (tail_reads target) (tail_frames target)
        (tail_writes target) (.setRegs (quietPB_branchProg (I := L.inv) _ _ _))))

/-- RET's program, `Rn` public. -/
theorem program_pair (rn : BitVec 5)
    (hrn : ∀ hn : rn.toNat < 31, Loc.gpr ⟨rn.toNat, hn⟩ ∈ L.pub) :
    ProgPair er L L L (Impl.Forms.Branch.Return.program rn)
      (Impl.Forms.Branch.Return.program rn) :=
  pair_bump (pair_peek (V := Eq)
    (fun s s' h => by
      unfold Impl.Forms.Branch.Compare.gprValue
      split
      · rename_i hn
        exact IsaWitness.Std.agree_gpr h.regs ⟨rn.toNat, hn⟩ (hrn hn)
      · rfl)
    (fun a b hab => by
      subst hab
      exact targetCheck_pair hI hclosed hinv hcall hbr a))
end pair

end RetPrecise

section decode
variable {er : Event → Event} [A : Facts]
variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem see_mem_writes : Loc.bInt .SEE ∈ retWritesP := by decide

/-- RET at `⟨pub, pubMem, ProfOffInv⟩`, any `sinv` kept by RET: `sret_decode_pair_off` with the
form read set replaced by the instance's (`Rn` and `branchReads`). -/
theorem sret_decode_pair_offP (hstep : Impl.Forms.Branch.RET.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (real : Type) [SailReal real] (pc : Int)
    (hok : ∀ s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady Impl.Forms.Branch.RET.form s)
    (hu' : UserReady Impl.Forms.Branch.RET.form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInv }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x)) s s' :=
  have hw : ∀ w ∈ retWritesP, isVlow w = false := by decide
  have hwb : ∀ w ∈ retWritesP,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  have hws : ∀ w ∈ retWritesP, ∀ l ∈ speReads, w.overlaps l = false := by decide
  have hcl := closed_of_noVlow hvl hw
  have hinvW : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, ProfOffInv r → ProfOffInv (g r) := fun _ _ fr hsub _ h =>
    profOffInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
      (fun w hm => (hwb w (hsub w hm)).2) (fun w hm => hws w (hsub w hm)) h
  have hsee : ∀ l ∈ pub, l ∈ IsaWitness.Std.BtiStep.seeFootprint ∨
      (l ∈ pub ∧ ∀ w ∈ IsaWitness.Std.BtiStep.seeFootprint, w.overlaps l = false) := fun l hl => by
    cases ho : (Loc.bInt .SEE).overlaps l
    · exact .inr ⟨hl, fun w hw => by
        simp only [IsaWitness.Std.BtiStep.seeFootprint, List.mem_singleton] at hw
        subst hw; exact ho⟩
    · exact .inl (by rw [← hcl l hl _ see_mem_writes ho]; exact List.mem_singleton_self _)
  have hseeI : ∀ (see : Int) r, ProfOffInv r → ProfOffInv (Register.SEE.set see r) := fun _ _ h =>
    profOffInv_frames (IsaWitness.Std.BtiStep.see_frames _) (by decide) (by decide) (by decide) h
  SPairAt.ofPairAt
    (decode_pair Impl.Forms.Branch.RET.data rfl hstep
      (Export.covers Impl.Forms.Branch.RET.form Impl.Forms.Branch.RET.data rfl)
      (btiCases_ctx _ _ _ hf) real x
      (fun c hc => pair_btiCases (L := ⟨pub, pubMem, ProfOffInv⟩) Impl.Forms.Branch.RET.exec
        Impl.Forms.Branch.RET.form.seeIndex [4009] hsee (hseeI _)
        (fun (r : Regs) (h : ProfOffInv r) => profInv_noBti h.1) x
        (RetPrecise.program_pair (L := ⟨pub, pubMem, ProfOffInv⟩)
          (fun (r : Regs) (h : ProfOffInv r) => h.1) hcl hinvW
          (branchProfilePair_profOff (L := ⟨pub, pubMem, ProfOffInv⟩)
            (fun (r : Regs) (h : ProfOffInv r) => h.2) hspe hpm
            hamb (fun _ _ h hr => profOffInv_amb h hr)) hbr x.Rn hrn) c hc real)
      pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)
end decode

end IsaWitness.Release.TwoRun
