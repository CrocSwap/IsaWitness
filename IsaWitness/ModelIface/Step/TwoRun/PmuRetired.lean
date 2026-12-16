/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.ModelIface.Arch.Interface.PmuRetired

/-!
# `ModelIface.Step.TwoRun.PmuRetired`: draw agreement for `PMUEvent INST_RETIRED` (CT0 O6)

`pmuInstRetired_choice_agree`: the INST_RETIRED copy of `pmuInstSpec_choice_agree`, for states
with `Debug.Off`, `Debug.UserCtx` and `FEAT_PMUv3_ICNTR` not implemented, where the action runs as
`pmuNoIcnt` (`ModelIface.Arch.PmuRetired.Facts`), the reads-frame of `pmuShape`.
-/

public section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

theorem pmuNoIcnt_eq_shape (ev : BitVec 16) :
    IsaWitness.ModelIface.Arch.PmuRetired.pmuNoIcnt ev = pmuShape ev := rfl

/-- `PMUEvent PMU_EVENT_INST_RETIRED` without `FEAT_PMUv3_ICNTR`: equal `choiceState` and
`choiceOcc` from `Agree midLocs`. -/
theorem pmuInstRetired_choice_agree [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [hR : IsaWitness.ModelIface.Arch.PmuRetired.Facts]
    {s₁ s₂ t₁ t₂ : State}
    (hoff₁ : Debug.Off s₁) (hu₁ : Debug.UserCtx s₁)
    (hic₁ : featureAt s₁.regs .FEAT_PMUv3_ICNTR = false)
    (hoff₂ : Debug.Off s₂) (hu₂ : Debug.UserCtx s₂)
    (hic₂ : featureAt s₂.regs .FEAT_PMUv3_ICNTR = false)
    (hreg : Agree midLocs s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : PMUEvent PMU_EVENT_INST_RETIRED s₁ = .ok () t₁)
    (h₂ : PMUEvent PMU_EVENT_INST_RETIRED s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  rw [hR.pmuRetired_eq s₁ hoff₁ hu₁ hic₁, pmuNoIcnt_eq_shape] at h₁
  rw [hR.pmuRetired_eq s₂ hoff₂ hu₂ hic₂, pmuNoIcnt_eq_shape] at h₂
  exact pmuShape_choice_agree PMU_EVENT_INST_RETIRED hreg hcs hocc h₁ h₂

end IsaWitness.ModelIface.Step.TwoRun
