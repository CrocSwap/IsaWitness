/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdp
public import IsaWitness.Release.TwoRun.CycleDecAluShiftR
public import IsaWitness.Release.TwoRun.MemReadPProofY

/-! Lift a decoder with a separate error relation and transient readiness. -/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Leak
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
set_option autoImplicit false

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `decodeExecute_spair_of_srule_R` for a decoder rule whose error outcomes are related only by
`Err`: the first run's error is excluded at the `I ∧ R` start state by `hnoerr`. -/
theorem decodeExecute_spair_of_sruleE_R {L : Lab} {I R : State → Prop} {S' : SLab}
    {Err : State → State → Prop} {form : Form} {Fields : Type}
    (encode : Fields → BitVec 32) (x : Fields) (hpc : Loc.field ._PC ∈ L.pub)
    (hready : ∀ s, I s → R s → UserReady form s)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (encode x) : SailM Unit) s = .error e t → False)
    (hrule : ∀ (pc : Int) (s s' : State), UserReady form s → UserReady form s' →
      SLow ⟨L, I⟩ s s' → SPairAtE er Err S' (fun _ _ => True)
        (__DecodeA64 (real := real) pc (encode x) : SailM Unit)
        (__DecodeA64 (real := real) pc (encode x)) s s') :
    SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (__DecodeExecute (real := real) .__A64 (encode x))
      (__DecodeExecute (real := real) .__A64 (encode x)) :=
  have hbody : SPairM er ⟨L, fun s => I s ∧ R s⟩ ⟨L, fun s => I s ∧ R s⟩ S' Eq
      (decodeBody (real := real) (encode x)) (decodeBody (real := real) (encode x)) :=
    decodeBody_spair (encode x) hpc fun s s' hs =>
      SPairAtE.toSPairAt_noerr (hrule _ s s' (hready s hs.2.1.1 hs.2.1.2)
        (hready s' hs.2.2.1 hs.2.2.2) ⟨hs.1, hs.2.1.1, hs.2.2.1⟩)
        (fun e t h => hnoerr _ s e t hs.2.1.1 hs.2.1.2 h)
  decodeExecute_spair' (encode x) (SLab.Le.refl _) (fun s h => hhalt s h.1)
    (fun s h => hhalt s h.1) hbody hbody

end IsaWitness.Release.TwoRun
