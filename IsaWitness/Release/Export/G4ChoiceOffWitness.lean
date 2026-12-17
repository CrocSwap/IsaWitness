/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LtbCt0Witness
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.ModelIface.Arch.Export.PmuOcc
public import IsaWitness.ModelIface.Step.Export.ChoiceAgreeOff
public import IsaWitness.Release.TwoRun.RetOffDefs
@[expose] public noncomputable section
/-!
# IsaWitness.Release.Export.G4ChoiceOffWitness

D2049 witnesses (CT0 T6(3) G4): the CT0 example state `stK true` satisfies `Debug.Off`,
`Debug.UserCtx` and `FEAT_PMUv3_ICNTR = false` at once, so `pmuEvent_keeps_choice` and
`pmuEvent_choice_agreeOff` have real `.ok` runs. `spePre_choice_agreeOff` has a real pair:
`stK true` and `stK false` (distinct memory, same registers and choice state), both with `.ok` runs.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Release.Export.LtbCt0Witness (stK regsK regs_stK stK_choice stK_occ)

namespace IsaWitness.Release.Export.G4ChoiceOffWitness

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- `FEAT_PMUv3_ICNTR` is not implemented at the CT0 example registers. -/
theorem noIcntr (k : Bool) : featureAt (stK k).regs .FEAT_PMUv3_ICNTR = false := by
  rw [regs_stK]; decide +kernel

private theorem noIcntr202 (k : Bool) : (stK k).regs.FeatureImpl[202] = false := by
  rw [regs_stK]; decide +kernel

/-- `pmuEvent_keeps_choice`'s hypotheses hold together, with a real `.ok` run, for every event. -/
theorem pmuEvent_keeps_choice_witness :
    ∀ ev : BitVec 16, ∃ s t, Debug.Off s ∧ Debug.UserCtx s ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧ (PMUEvent ev : SailM Unit) s = .ok () t := by
  intro ev
  obtain ⟨_, t, h, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.pmu_quietOcc (stK true)
      (LtbCt0Witness.off true)
      (LtbCt0Witness.user true) (noIcntr202 true) ev
  exact ⟨stK true, t, LtbCt0Witness.off true, LtbCt0Witness.user true, noIcntr true, h⟩

/-- `pmuEvent_choice_agreeOff`'s hypotheses hold together on two distinct states. -/
theorem pmuEvent_choice_agreeOff_witness : ∀ ev : BitVec 16, ∃ s₁ s₂ t₁ t₂, s₁ ≠ s₂ ∧
    Debug.Off s₁ ∧ Debug.Off s₂ ∧ Debug.UserCtx s₁ ∧ Debug.UserCtx s₂ ∧
    featureAt s₁.regs .FEAT_PMUv3_ICNTR = false ∧ featureAt s₂.regs .FEAT_PMUv3_ICNTR = false ∧
    s₁.choiceState = s₂.choiceState ∧ s₁.choiceOcc = s₂.choiceOcc ∧
    (PMUEvent ev : SailM Unit) s₁ = .ok () t₁ ∧ (PMUEvent ev : SailM Unit) s₂ = .ok () t₂ := by
  intro ev
  obtain ⟨_, t₁, h₁, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.pmu_quietOcc (stK true)
      (LtbCt0Witness.off true)
      (LtbCt0Witness.user true) (noIcntr202 true) ev
  obtain ⟨_, t₂, h₂, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.pmu_quietOcc (stK false)
      (LtbCt0Witness.off false)
      (LtbCt0Witness.user false) (noIcntr202 false) ev
  refine ⟨stK true, stK false, t₁, t₂, ?_, LtbCt0Witness.off true, LtbCt0Witness.off false,
    LtbCt0Witness.user true, LtbCt0Witness.user false, noIcntr true, noIcntr false,
    stK_choice _ _, stK_occ _ _, h₁, h₂⟩
  intro he
  exact LtbCt0Witness.limbs_differ (by rw [he])

/-- `spePre_choice_agreeOff`'s hypotheses hold together on two distinct states. -/
theorem spePre_choice_agreeOff_witness : ∃ s₁ s₂ t₁ t₂, s₁ ≠ s₂ ∧
    Debug.Off s₁ ∧ Debug.Off s₂ ∧ Agree SpeQuery.speReads s₁.regs s₂.regs ∧
    s₁.choiceState = s₂.choiceState ∧ s₁.choiceOcc = s₂.choiceOcc ∧
    SPEPreExecution () s₁ = .ok () t₁ ∧ SPEPreExecution () s₂ = .ok () t₂ := by
  obtain ⟨t₁, h₁, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.spePre_quiet (stK true)
      (LtbCt0Witness.off true)
  obtain ⟨t₂, h₂, -⟩ :=
    _root_.IsaWitness.Std.Debug.Off.spePre_quiet (stK false)
      (LtbCt0Witness.off false)
  refine ⟨stK true, stK false, t₁, t₂, ?_, LtbCt0Witness.off true, LtbCt0Witness.off false,
    ?_, stK_choice _ _, stK_occ _ _, h₁, h₂⟩
  · intro he
    exact LtbCt0Witness.limbs_differ (by rw [he])
  · rw [regs_stK, regs_stK]
    exact fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _

/-- The `ctlReads` entries outside `cyclePubP` are exactly MDCCSR_EL0, `__GIC_Pending`, PMCR_EL0,
PMEVTYPER_EL0, `_PMEVTYPER`, BRBCR_EL1 and BRBCR_EL2 (the list `speReads_avoids_nonPub` and the
G4 report use), checked rather than stated. -/
theorem ctlReads_nonPub_eq :
    IsaWitness.ModelIface.Step.ChoiceAgreeOff.ctlReads.filter
        (fun l => !(IsaWitness.Release.TwoRun.cyclePubP.contains l)) =
      [.bBitVec_64 .MDCCSR_EL0, .bOption_InterruptID .__GIC_Pending, .bBitVec_64 .PMCR_EL0,
        .bVector_BitVec_64_32 .PMEVTYPER_EL0, .bVector_BitVec_32_31 ._PMEVTYPER,
        .bBitVec_64 .BRBCR_EL1, .bBitVec_64 .BRBCR_EL2] := by
  decide

end IsaWitness.Release.Export.G4ChoiceOffWitness
end
