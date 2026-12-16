/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleForm
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.TwoRun.CycleDecAddSubImm`: the cycle's decode step for ADD/SUB (immediate) (C6 hdec)

`decodeExecute_spair_of_rule`: a per-form decoder rule (`PairAt`, from `UserReady` states of the
form, any instruction address) lifts to the cycle's decode step `__DecodeExecute .__A64 w`
(`SPairM`, the SEE-retry path included) once the state invariant `sinv` gives `UserReady` and
"not halted" and is preserved by the decoder. Instances for ADD, ADDS, SUB and SUBS (immediate):
from the ALU label `aluLab pub pubMem` to the same minus the written footprint. These are the
`hdec` premises of `instructionExecute_spairAt` for a fetched word that is one of these forms (the
error label is the input label). Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.FormsStepDataProcImm
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- A per-form decoder rule, lifted to the cycle's decode step. -/
theorem decodeExecute_spair_of_rule {S S' : SLab} {form : Form} {Fields : Type}
    (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hready : ∀ s, S.sinv s → UserReady form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      Low S.lab s s' → PairAt er S.lab S'.lab (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s')
    (hok : ∀ (pc : Int) s t, S.sinv s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .ok () t → S'.sinv t)
    (herr : ∀ (pc : Int) s e t, S.sinv s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → S.sinv t) :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (encode x))
      (__DecodeExecute (real := real) .__A64 (encode x)) := by
  have hbody : SPairM er S S S' Eq (decodeBody (real := real) (encode x))
      (decodeBody (real := real) (encode x)) :=
    decodeBody_spair_of_form encode x hpc hready fun pc s s' hu hu' hs =>
      SPairAt.ofPairAt (hrule pc s s' hu hu' hs.1)
        (fun _ t h => hok pc s t hs.2.1 h) (fun _ t h => hok pc s' t hs.2.2 h)
        (fun e t h => herr pc s e t hs.2.1 h) (fun e t h => herr pc s' e t hs.2.2 h)
  exact decodeExecute_spair' (encode x) (SLab.Le.refl _) hhalt hhalt hbody hbody

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {pub : List Loc} {pubMem : Nat → Prop} {S S' : SLab} (x : Fields)
  (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
include hf hpc

/-- ADD (immediate): the cycle's decode step, from `aluLab pub pubMem` to the same minus `Rd`. -/
theorem add_decodeExecute_spair (hS : S.lab = aluLab pub pubMem)
    (hS' : S'.lab = (aluLab pub pubMem).drop (resultFootprint false x))
    (hready : ∀ s, S.sinv s → UserReady Add.form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hok : ∀ (pc : Int) s t, S.sinv s →
      (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .ok () t → S'.sinv t)
    (herr : ∀ (pc : Int) s e t, S.sinv s →
      (__DecodeA64 (real := real) pc (Add.encode x) : SailM Unit) s = .error e t → S.sinv t) :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (Add.encode x))
      (__DecodeExecute (real := real) .__A64 (Add.encode x)) :=
  decodeExecute_spair_of_rule Add.encode x (hS ▸ hpc) hready hhalt
    (fun pc s s' hu hu' hs => by
      rw [hS, hS'] at *
      exact add_decode_pair hf real x pc hs step_add_data hu hu') hok herr

/-- ADDS (immediate): the cycle's decode step, from `aluLab pub pubMem` to the same minus `Rd`
and NZCV. -/
theorem adds_decodeExecute_spair (hS : S.lab = aluLab pub pubMem)
    (hS' : S'.lab = (aluLab pub pubMem).drop (resultFootprint true x))
    (hready : ∀ s, S.sinv s → UserReady Adds.form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hok : ∀ (pc : Int) s t, S.sinv s →
      (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .ok () t → S'.sinv t)
    (herr : ∀ (pc : Int) s e t, S.sinv s →
      (__DecodeA64 (real := real) pc (Adds.encode x) : SailM Unit) s = .error e t → S.sinv t) :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (Adds.encode x))
      (__DecodeExecute (real := real) .__A64 (Adds.encode x)) :=
  decodeExecute_spair_of_rule Adds.encode x (hS ▸ hpc) hready hhalt
    (fun pc s s' hu hu' hs => by
      rw [hS, hS'] at *
      exact adds_decode_pair hf real x pc hs step_adds_data hu hu') hok herr

/-- SUB (immediate): the cycle's decode step, from `aluLab pub pubMem` to the same minus `Rd`. -/
theorem sub_decodeExecute_spair (hS : S.lab = aluLab pub pubMem)
    (hS' : S'.lab = (aluLab pub pubMem).drop (resultFootprint false x))
    (hready : ∀ s, S.sinv s → UserReady Sub.form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hok : ∀ (pc : Int) s t, S.sinv s →
      (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .ok () t → S'.sinv t)
    (herr : ∀ (pc : Int) s e t, S.sinv s →
      (__DecodeA64 (real := real) pc (Sub.encode x) : SailM Unit) s = .error e t → S.sinv t) :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (Sub.encode x))
      (__DecodeExecute (real := real) .__A64 (Sub.encode x)) :=
  decodeExecute_spair_of_rule Sub.encode x (hS ▸ hpc) hready hhalt
    (fun pc s s' hu hu' hs => by
      rw [hS, hS'] at *
      exact sub_decode_pair hf real x pc hs step_sub_data hu hu') hok herr

/-- SUBS (immediate): the cycle's decode step, from `aluLab pub pubMem` to the same minus `Rd`
and NZCV. -/
theorem subs_decodeExecute_spair (hS : S.lab = aluLab pub pubMem)
    (hS' : S'.lab = (aluLab pub pubMem).drop (resultFootprint true x))
    (hready : ∀ s, S.sinv s → UserReady Subs.form s)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hok : ∀ (pc : Int) s t, S.sinv s →
      (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .ok () t → S'.sinv t)
    (herr : ∀ (pc : Int) s e t, S.sinv s →
      (__DecodeA64 (real := real) pc (Subs.encode x) : SailM Unit) s = .error e t → S.sinv t) :
    SPairM er S S S' Eq (__DecodeExecute (real := real) .__A64 (Subs.encode x))
      (__DecodeExecute (real := real) .__A64 (Subs.encode x)) :=
  decodeExecute_spair_of_rule Subs.encode x (hS ▸ hpc) hready hhalt
    (fun pc s s' hu hu' hs => by
      rw [hS, hS'] at *
      exact subs_decode_pair hf real x pc hs step_subs_data hu hu') hok herr

end IsaWitness.Release.TwoRun
