/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecAluShift
public import IsaWitness.Release.TwoRun.CycleDecAddSubImm
public import IsaWitness.Release.Export.FormsStepBranchGcs

/-!
# `Release.TwoRun.CycleDecRet`: RET's cycle decode step and the label invariant swap (CT0 A2)

The ALU rules use the label invariant `NoBti` (`aluLab`); RET's rule uses `ProfInv` (BTYPE clear,
FEAT_GCS not implemented), which implies `NoBti` (`profInv_noBti`). `SLab.le_invSwap`: when the
state invariant `sinv` implies the target label invariant, the labels differing only in their
register invariant are interchangeable (`SLab.Le` both ways). So one state invariant that implies
`ProfInv` serves both kinds of step (`aluLab_le_prof`, `prof_le_aluLab`).

`ret_decodeExecute_spair`: RET's cycle decode step at `⟨⟨pub, pubMem, ProfInv⟩, sinv⟩`, the
public set unchanged, from `sret_decode_pair`. Its premises: the target register and the
branch-control registers public (`hR`), no public SIMD low half (`hvl`), `sinv` kept by the
decoder (`hok`, `herr`), and OPEN `ProfilePair` (profiling: SPE/BRBE).

`retG_decodeExecute_spair`: the same at the invariant `GcsInv` (BTYPE clear, SPE, BRBE and GCS not
implemented: a configuration fact carried in the label, chip-agnostic), with NO `ProfilePair`
premise: under it no model call or value draw is reachable (`quiet_RET`). `GcsInv` implies `NoBti`
too (`gcs_le_aluLab`, `aluLab_le_gcs`). Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

/-- Labels that differ only in their register invariant are related when the state invariant
implies the target's register invariant. -/
theorem SLab.le_invSwap {pub : List Loc} {pubMem : Nat → Prop} {I I' : Regs → Prop}
    {sinv : State → Prop} (h : ∀ s, sinv s → I' s.regs) :
    SLab.Le ⟨⟨pub, pubMem, I⟩, sinv⟩ ⟨⟨pub, pubMem, I'⟩, sinv⟩ :=
  fun s s' hs => ⟨⟨hs.1.regs, hs.1.choice, hs.1.occ, hs.1.mem, h s hs.2.1, h s' hs.2.2⟩,
    hs.2.1, hs.2.2⟩

/-- From RET's label to the ALU label (`ProfInv` implies `NoBti`). -/
theorem prof_le_aluLab {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfInv s.regs) :
    SLab.Le ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ :=
  SLab.le_invSwap fun s hs => profInv_noBti (h s hs)

/-- From the ALU label to RET's label, when the state invariant gives `ProfInv`. -/
theorem aluLab_le_prof {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → ProfInv s.regs) :
    SLab.Le ⟨aluLab pub pubMem, sinv⟩ ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ :=
  SLab.le_invSwap h

/-- From the `GcsInv` label to the ALU label (`GcsInv` implies `NoBti`). -/
theorem gcs_le_aluLab {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → GcsInv s.regs) :
    SLab.Le ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ ⟨aluLab pub pubMem, sinv⟩ :=
  SLab.le_invSwap fun s hs => brInv_noBti (h s hs).1

/-- From the ALU label to the `GcsInv` label, when the state invariant gives `GcsInv`. -/
theorem aluLab_le_gcs {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (h : ∀ s, sinv s → GcsInv s.regs) :
    SLab.Le ⟨aluLab pub pubMem, sinv⟩ ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ :=
  SLab.le_invSwap h

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- RET: the cycle's decode step at RET's label, public set unchanged. -/
theorem ret_decodeExecute_spair {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hprof : ProfilePair er ⟨pub, pubMem, ProfInv⟩)
    (hhalt : ∀ s, sinv s → haltedAt s.regs = false)
    (hready : ∀ s, sinv s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t) :
    SPairM er ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩
      ⟨⟨pub, pubMem, ProfInv⟩, sinv⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.Branch.RET.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sret_decode_pair step_ret hf hvl hR hprof real x pc (hok pc) (herr pc) hu hu' hs

/-- RET under `GcsInv`: the cycle's decode step, public set unchanged, no profiling premise. -/
theorem retG_decodeExecute_spair {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hhalt : ∀ s, sinv s → haltedAt s.regs = false)
    (hready : ∀ s, sinv s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ (pc : Int) s e t, sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t) :
    SPairM er ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩
      ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) := by
  have hwb : ∀ w ∈ Impl.Forms.Branch.RET.data.writes,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  have hw : ∀ w ∈ Impl.Forms.Branch.RET.data.writes, isVlow w = false := by decide
  exact decodeExecute_spair_of_rule (S := ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩)
    (S' := ⟨⟨pub, pubMem, GcsInv⟩, sinv⟩) Impl.Forms.Branch.RET.data.encode x hpc hready
    hhalt
    (fun pc _ _ hu hu' hs => quietForm_decode_pair (L := ⟨pub, pubMem, GcsInv⟩) _ _ rfl rfl
      step_ret hR
      (closed_of_noVlow hvl hw)
      (fun _ _ fr hsub _ h => gcsInv_frames fr (fun w hm => (hwb w (hsub w hm)).1)
        (fun w hm => (hwb w (hsub w hm)).2) h)
      (quiet_btiCases (fun _ h => h.1) _ _ _ quiet_RET) (btiCases_ctx _ _ _ hf) real x pc hu hu'
      hs) hok herr

end IsaWitness.Release.TwoRun
