/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleChoice
public import IsaWitness.ModelIface.Step.Export.TwoRunProfileOff
public import IsaWitness.ModelIface.Arch.Export.PmuRetired
import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleChoiceRetired`: discharging `hpmuR` (CT0 O6)

`pmuInstRetired_quietChoicePair_discharged`: `QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED)`
(the `hpmuR` premise of `instructionExecute_spair_stepFetched` and the CT0 chain) from the
premises of `pmuInstSpec_quietChoicePair_discharged` plus `FEAT_PMUv3_ICNTR` not implemented
(a chip fact; GB10 has none). With it implemented, `PMUEvent INST_RETIRED` would end with
`IncrementInstructionCounter`, which branches on the `CycleAmbient` counter `PMICNTR_EL0`.
-/

public section
namespace IsaWitness.Release.TwoRun
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (midLocs pmuInstRetired_choice_agree)
set_option autoImplicit false

/-- Discharges `QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED)` from `Agree midLocs` on
`SLow S` pairs, `Debug.Off`, `Debug.UserCtx`, `FEAT_PMUv3_ICNTR = false`, and `S.sinv`
insensitivity to `CycleAmbient` + `choiceOcc` updates. -/
theorem pmuInstRetired_quietChoicePair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s)
    (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hicntr : ∀ s, S.sinv s → featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (hagree : ∀ s s' : State, SLow S s s' → Agree midLocs s.regs s'.regs)
    (hsinvAmb : ∀ s t : State, S.sinv s → t.mem = s.mem →
      Footprint.restore CycleAmbient s.regs t.regs = s.regs → S.sinv t) :
    QuietChoicePair S (PMUEvent PMU_EVENT_INST_RETIRED) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  obtain ⟨_, hocc⟩ := pmuInstRetired_choice_agree (hoff s h.2.1) (huser s h.2.1)
    (hicntr s h.2.1) (hoff s' h.2.2) (huser s' h.2.2) (hicntr s' h.2.2) (hagree s s' h)
    h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hmem, -, -, -, hrest⟩ :=
    hP.pmu_quiet s (hoff s h.2.1) (huser s h.2.1) PMU_EVENT_INST_RETIRED
  obtain ⟨u', hu', hmem', -, -, -, hrest'⟩ :=
    hP.pmu_quiet s' (hoff s' h.2.2) (huser s' h.2.2) PMU_EVENT_INST_RETIRED
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hsinvAmb s t h.2.1 hmem hrest, hsinvAmb s' t' h.2.2 hmem' hrest'⟩

end IsaWitness.Release.TwoRun
