/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuOcc
@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Export.PmuOcc

[X]: under `Debug.Off`, `Debug.UserCtx` and no `FEAT_PMUv3_ICNTR`, `PMUEvent ev`
succeeds and keeps `choiceState` and `choiceOcc` (`pmuEvent_keeps_choice`), so two runs agree
on them with no register agreement (`pmuEvent_choice_agreeOff`). The proof is
`Arch.Debug.Internal.Off.PmuOcc.pmu_quietOcc`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.ModelIface.Step.ChoiceAgreeOff
set_option autoImplicit false
open IsaWitness.Std

section Pmu
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
private theorem icntr_202 {s : State} (hic : featureAt s.regs .FEAT_PMUv3_ICNTR = false) :
    s.regs.FeatureImpl[202] = false := by
  have e : Int.toNatChecked (num_of_Feature .FEAT_PMUv3_ICNTR) = 202 := by decide
  simp only [featureAt, e] at hic
  simpa using hic

/-- **Per run**: under `Debug.Off`, `Debug.UserCtx` and no `FEAT_PMUv3_ICNTR`, `PMUEvent ev`
succeeds and keeps `choiceState` and `choiceOcc`, for every event (overflow paths included: the
instruction counter, the only drawing callee, is not reached). No register agreement is assumed. -/
theorem pmuEvent_keeps_choice (ev : BitVec 16) {s : State} (hoff : Debug.Off s)
    (hu : Debug.UserCtx s) (hic : featureAt s.regs .FEAT_PMUv3_ICNTR = false) :
    ∃ t, (PMUEvent ev : SailM Unit) s = .ok () t ∧
      t.choiceState = s.choiceState ∧ t.choiceOcc = s.choiceOcc := by
  obtain ⟨_, t, h, hq⟩ := IsaWitness.Std.Debug.Off.pmu_quietOcc s hoff hu (icntr_202 hic) ev
  obtain ⟨t', h', -, -, -, hcs, -⟩ := IsaWitness.Std.Debug.Off.pmu_quiet s hoff hu ev
  rw [h] at h'
  cases h'
  exact ⟨t, h, hcs, hq.2.1⟩

/-- **Pair** (corollary): from equal `choiceState` and `choiceOcc`, both runs succeed and end with
equal ones, with no agreement on any register. -/
theorem pmuEvent_choice_agreeOff (ev : BitVec 16) {s₁ s₂ : State}
    (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂) (hu₁ : Debug.UserCtx s₁)
    (hu₂ : Debug.UserCtx s₂) (hic₁ : featureAt s₁.regs .FEAT_PMUv3_ICNTR = false)
    (hic₂ : featureAt s₂.regs .FEAT_PMUv3_ICNTR = false)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc) :
    ∃ t₁ t₂, (PMUEvent ev : SailM Unit) s₁ = .ok () t₁ ∧ (PMUEvent ev : SailM Unit) s₂ = .ok () t₂ ∧
      t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨t₁, h₁, c₁, o₁⟩ := pmuEvent_keeps_choice ev hoff₁ hu₁ hic₁
  obtain ⟨t₂, h₂, c₂, o₂⟩ := pmuEvent_keeps_choice ev hoff₂ hu₂ hic₂
  exact ⟨t₁, t₂, h₁, h₂, c₁.trans (hcs.trans c₂.symm), o₁.trans (hocc.trans o₂.symm)⟩

end Pmu

end IsaWitness.ModelIface.Step.ChoiceAgreeOff
end
