/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffLtb
public import IsaWitness.Release.TwoRun.CycleForm

/-!
# `Release.TwoRun.RetOffR`: satisfiable cycle decode rules for RET (vacuity fix)

`ret_decodeExecute_spair_off` / `_offS` ask `∀ s, sinv s → UserReady RET.form s` and `sinv`
after the decode (`hok`), where the decode has set `SEE := RET.form.seeIndex`. Since `UserReady` has
`SEE < seeIndex`, only an empty `sinv` meets both: those rules are sound but unusable. Here, as in
`CycleDecAluShiftR` (tworun), the start label is `⟨L, I ∧ R⟩`, where `R` gives `UserReady` and
need not survive the decode, the end label is `⟨L, I⟩`, and `hnoerr` (the word's decode does not
fail from a start state) moves errors to the start label. The lift is carried here
(`decodeExecute_spair_of_sruleReady`, the same statement as tworun's
`decodeExecute_spair_of_srule_R`) so this module does not wait on `CycleDecAluShiftR`.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.Release.Export.FormsStep.BranchGcs
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]

/-- A pair is a pair at any error label when the first run cannot fail. -/
theorem SPairAt.relabelNoErr {ε α β : Type} {Se Se₁ S' : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {s s' : State}
    (h : SPairAt er Se S' V m m' s s') (hno : ∀ e t, m s = .error e t → False) :
    SPairAt er Se₁ S' V m m' s s' := by
  unfold SPairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at h; exact h
    | error e t' => rw [h₁, h₂] at h; exact h.elim
  | error e t => exact (hno e t h₁).elim

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A per-form decoder rule at the `I` label lifts to the cycle's decode step from the `I ∧ R`
label, given that `R` gives `UserReady` and the decode does not fail there. -/
theorem decodeExecute_spair_of_sruleReady {L : Lab} {I R : State → Prop} {S' : SLab}
    {form : Form} {Fields : Type} (encode : Fields → BitVec 32) (x : Fields)
    (hpc : Loc.field ._PC ∈ L.pub)
    (hready : ∀ s, I s → R s → UserReady form s)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → False)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow ⟨L, I⟩ s s' → SPairAt er ⟨L, I⟩ S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') :
    SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (__DecodeExecute (real := real) .__A64 (encode x))
      (__DecodeExecute (real := real) .__A64 (encode x)) :=
  have hbody : SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (decodeBody (real := real) (encode x)) (decodeBody (real := real) (encode x)) :=
    decodeBody_spair (encode x) hpc fun s s' hs =>
      SPairAt.relabelNoErr (hrule _ s s' (hready s hs.2.1.1 hs.2.1.2)
        (hready s' hs.2.2.1 hs.2.2.2) ⟨hs.1, hs.2.1.1, hs.2.2.1⟩)
        (fun e t h => hnoerr _ s e t hs.2.1.1 hs.2.1.2 h)
  decodeExecute_spair' (encode x) (SLab.Le.refl _) (fun s h => hhalt s h.1)
    (fun s h => hhalt s h.1) hbody hbody

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

/-- RET: the cycle's decode step at the profiling-off label from the `I ∧ R` label to the `I`
label, with no profiling premise. -/
theorem ret_decodeExecute_spair_offR {pub : List Loc} {pubMem : Nat → Prop}
    {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, ProfOffInv⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, ProfOffInv⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, ProfOffInv⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  decodeExecute_spair_of_sruleReady Impl.Forms.Branch.RET.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      sret_decode_pair_off step_ret hf hvl hR hspe hpm hamb real x pc (hok pc) (herr pc) hu hu' hs

/-- `ret_decodeExecute_spair_offR` at any register invariant `I'` implied by the start scope
(`ProfOffInv` from it), as `ret_decodeExecute_spair_offS`. -/
theorem ret_decodeExecute_spair_offSR {pub : List Loc} {pubMem : Nat → Prop}
    {I R : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, I s → ProfOffInv s.regs) (hI' : ∀ s, I s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Branch.RET.form s)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  SPairM.mono (SLab.le_invSwap fun s h => hI s h.1) (SLab.le_invSwap fun s h => hI' s h.1)
    (SLab.le_invSwap hI') (fun _ _ h => h)
    (ret_decodeExecute_spair_offR hf hpc hvl hR hspe hpm hamb hhalt hready x hok herr hnoerr)

end IsaWitness.Release.TwoRun
