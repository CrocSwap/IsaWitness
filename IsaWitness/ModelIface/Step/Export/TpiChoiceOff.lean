/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll
@[expose] public section
/-!
# `ModelIface.Step.Export.TpiChoiceOff`: G4 TPI claim

`TakePendingInterrupts req` returning `false` on both runs at EL0 AArch64 leaves equal
`choiceState` and `choiceOcc`, from agreement on `pollPubReads ∪ {PSTATE.EL, PSTATE.nRW}` and equal
choice inputs. Nothing is assumed about `__GIC_Pending`, the `PSTATE` masks, `_EDSCR` or
`MDCCSR_EL0`; `FEAT_NMI` is read through `FeatureImpl`, which is in `pollPubReads`, so no
`FEAT_NMI` hypothesis is needed. The proof is `TwoRun.TpiPoll` (`CPair` walks).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.PollPub

namespace IsaWitness.ModelIface.Step.TpiChoiceOff
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **G4 TPI.** See the module docstring. -/
theorem takePending_false_choice_agreeOff (req : InterruptReq) {V : List Loc}
    {s₁ s₂ t₁ t₂ : State}
    (hV : ∀ l ∈ pollPubReads, l ∈ V) (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V)
    (hu₁ : Debug.UserCtx s₁) (hu₂ : Debug.UserCtx s₂)
    (hreg : Agree V s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : TakePendingInterrupts req s₁ = .ok false t₁)
    (h₂ : TakePendingInterrupts req s₂ = .ok false t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc :=
  TwoRun.TpiPoll.takePending_false_cpair req hV hel hnrw hu₁ hu₂ hreg hcs hocc h₁ h₂

end IsaWitness.ModelIface.Step.TpiChoiceOff
end
