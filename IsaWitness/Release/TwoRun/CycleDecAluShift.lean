/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleForm
public import IsaWitness.Forms.TwoRun.SAluShift
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.TwoRun.CycleDecAluShift`: the cycle's decode step for the register ALU forms (CT0 A1)

`decodeExecute_spair_of_srule`: a per-form state-invariant decoder rule (`SPairAt` from `SLow S`
and `UserReady` states, any instruction address, error label `S`) lifts to the cycle's decode step
`__DecodeExecute .__A64 w` (`SPairM`, the SEE-retry path included), given that `sinv` implies
`UserReady` and "not halted". Instances for the seven register ALU/shift forms of `lessThanBit`
(`ADD`, `SUB`, `AND`, `BIC`, `ORN`, `ORR` shifted register, `UBFM`/`LSR`): from
`⟨aluLab pub pubMem, sinv⟩` to the same with `Rd` dropped, operands possibly secret. These are
the `hdec` premises of `instructionExecute_spairAt` at those words. Not a CT0 claim.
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
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A per-form state-invariant decoder rule, lifted to the cycle's decode step. -/
theorem decodeExecute_spair_of_srule {S S' : SLab} {form : Form} {Fields : Type}
    (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hready : ∀ s, S.sinv s → UserReady form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow S s s' → SPairAt er S S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (encode x))
      (__DecodeExecute (real := real) .__A64 (encode x)) :=
  have hbody : SPairM er S S S' Eq (decodeBody (real := real) (encode x))
      (decodeBody (real := real) (encode x)) :=
    decodeBody_spair_of_form encode x hpc hready hrule
  decodeExecute_spair' (encode x) (SLab.Le.refl _) hhalt hhalt hbody hbody

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub) (hocc : SInvOccIndep sinv)
  (hhalt : ∀ s, sinv s → haltedAt s.regs = false)
include hf hpc hocc hhalt

/-- ADD (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem addShift_decodeExecute_spair (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubShift.Add.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.AddSubShift.Add.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.AddSubShift.Add.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      saddShift_decode_pair step_add_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- SUB (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem subShift_decodeExecute_spair (x : Impl.Forms.AddSubShift.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.AddSubShift.Sub.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.AddSubShift.Sub.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.AddSubShift.Sub.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      ssubShift_decode_pair step_sub_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- AND (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem andShift_decodeExecute_spair (x : Impl.Forms.LogicalShift.And.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.And.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.LogicalShift.And.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.LogicalShift.And.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sandShift_decode_pair step_and_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- BIC (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem bicShift_decodeExecute_spair (x : Impl.Forms.LogicalShift.Bic.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Bic.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.LogicalShift.Bic.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.LogicalShift.Bic.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sbicShift_decode_pair step_bic_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- ORN (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem ornShift_decodeExecute_spair (x : Impl.Forms.LogicalShift.Orn.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Orn.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.LogicalShift.Orn.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.LogicalShift.Orn.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sornShift_decode_pair step_orn_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- ORR (shifted register): the cycle's decode step, `Rd` dropped. -/
theorem orrShift_decodeExecute_spair (x : Impl.Forms.LogicalShift.Orr.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.LogicalShift.Orr.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.LogicalShift.Orr.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.LogicalShift.Orr.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      sorrShift_decode_pair step_orr_shift_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

/-- UBFM (LSR immediate): the cycle's decode step, `Rd` dropped. -/
theorem ubfmShift_decodeExecute_spair (x : Impl.Forms.MaskImmediate.Fields)
    (hsinvSee : ∀ s, sinv s →
      sinv { s with regs := Register.SEE.set Impl.Forms.Bitfield.Ubfm.form.seeIndex s.regs })
    (hsinvX : ∀ v s, sinv s →
      sinv { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs })
    (hready : ∀ s, sinv s → UserReady Impl.Forms.Bitfield.Ubfm.form s) :
    SPairM er ⟨aluLab pub pubMem, sinv⟩ ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop (xFp x.Rd)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x)) :=
  decodeExecute_spair_of_srule Impl.Forms.Bitfield.Ubfm.data.encode x hpc hready hhalt
    fun pc _ _ hu hu' hs =>
      subfm_decode_pair step_ubfm_data hf hocc hsinvSee real x hsinvX pc hu hu' hs

end IsaWitness.Release.TwoRun
