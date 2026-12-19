/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleForm
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
Lift a per-form decoder rule to a paired decode step. This lemma does not require
readiness to survive the SEE write. Use the separate readiness condition in
`CycleDecAluShiftR` when instantiating a register operation.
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

end IsaWitness.Release.TwoRun
