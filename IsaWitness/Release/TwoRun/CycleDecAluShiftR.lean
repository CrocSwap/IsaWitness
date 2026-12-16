/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleForm
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.TwoRun.CycleDecAluShiftR`: satisfiable cycle decode rules for the register ALU forms

`CycleDecAluShift` asks `∀ s, sinv s → UserReady form s` and `sinv` closed under the decode's
`SEE := form.seeIndex` write (`hsinvSee`). `UserReady` contains `SEE < form.seeIndex`, so the two
together hold only for an empty `sinv`: those rules are sound but unusable. Here the start label
is `⟨aluLab pub pubMem, I ∧ R⟩`, where `R` gives `UserReady` and need not survive the decode, and
the end label is the `I` label minus `Rd`. The error label is the start label, which is
harmless since `hnoerr` says the word's decode never fails from a start state (as in
`ldp_decodeExecute_spair`). Instances: `ADD`, `SUB`, `AND`, `BIC`, `ORN`, `ORR` (shifted
register) and `UBFM`. These are the `hdec` premises at those words. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.FormsStepDataProcRegA IsaWitness.Release.Export.FormsStepDataProcImm
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]

/-- A pair is a pair at any error label when the first run cannot fail. -/
theorem SPairAt.reErr {ε α β : Type} {Se Se₁ S' : SLab} {V : α → β → Prop}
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
theorem decodeExecute_spair_of_srule_R {L : Lab} {I R : State → Prop} {S' : SLab} {form : Form}
    {Fields : Type} (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ L.pub)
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
      SPairAt.reErr (hrule _ s s' (hready s hs.2.1.1 hs.2.1.2) (hready s' hs.2.2.1 hs.2.2.2)
        ⟨hs.1, hs.2.1.1, hs.2.2.1⟩) (fun e t h => hnoerr _ s e t hs.2.1.1 hs.2.1.2 h)
  decodeExecute_spair' (encode x) (SLab.Le.refl _) (fun s h => hhalt s h.1)
    (fun s h => hhalt s h.1) hbody hbody

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {pub : List Loc} {pubMem : Nat → Prop} {I R : State → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hocc : SInvOccIndep I)
  (hhalt : ∀ s, I s → haltedAt s.regs = false)
include hf hpc hocc hhalt

/-- ADD: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem addShift_decodeExecute_spairR (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.AddSubShift.Add.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.AddSubShift.Add.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Add.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.AddSubShift.Add.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      saddShift_decode_pair step_add_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- SUB: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem subShift_decodeExecute_spairR (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.AddSubShift.Sub.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.AddSubShift.Sub.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.AddSubShift.Sub.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.AddSubShift.Sub.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      ssubShift_decode_pair step_sub_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- AND: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem andShift_decodeExecute_spairR (x : Impl.Forms.LogicalShift.And.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.LogicalShift.And.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LogicalShift.And.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.And.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.LogicalShift.And.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      sandShift_decode_pair step_and_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- BIC: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem bicShift_decodeExecute_spairR (x : Impl.Forms.LogicalShift.Bic.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.LogicalShift.Bic.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LogicalShift.Bic.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Bic.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.LogicalShift.Bic.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      sbicShift_decode_pair step_bic_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- ORN: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem ornShift_decodeExecute_spairR (x : Impl.Forms.LogicalShift.Orn.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.LogicalShift.Orn.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LogicalShift.Orn.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orn.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.LogicalShift.Orn.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      sornShift_decode_pair step_orn_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- ORR: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem orrShift_decodeExecute_spairR (x : Impl.Forms.LogicalShift.Orr.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.LogicalShift.Orr.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LogicalShift.Orr.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.LogicalShift.Orr.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.LogicalShift.Orr.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      sorrShift_decode_pair step_orr_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- UBFM: the cycle's decode step from the `I ∧ R` label, `Rd` dropped. -/
theorem ubfmShift_decodeExecute_spairR (x : Impl.Forms.MaskImmediate.Fields)
    (hsinvSee : ∀ s, I s →
      I { s with regs :=
        Register.SEE.set Impl.Forms.Bitfield.Ubfm.form.seeIndex s.regs })
    (hsinvX : ∀ v s, I s →
      I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Bitfield.Ubfm.form s)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Bitfield.Ubfm.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      ((⟨aluLab pub pubMem, I⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x)) :=
  decodeExecute_spair_of_srule_R Impl.Forms.Bitfield.Ubfm.data.encode x hpc hready hhalt hnoerr
    fun pc _ _ hu hu' hs =>
      subfm_decode_pair step_ubfm_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

end IsaWitness.Release.TwoRun
