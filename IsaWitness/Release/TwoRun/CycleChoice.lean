/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue
public import IsaWitness.Release.TwoRun.CycleMid
import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleChoice`: discharging `TpiChoicePair` & `QuietChoicePair` (D1712 WS8)

Discharges both OPEN choice-pairing premises of the C6 cycle prologue/mid using the single
reads-frame bridge (`ModelIface.Step.TwoRun.choiceAgree_of_query_requires`):
* `tpiChoicePair_discharged`: discharges `TpiChoicePair S req` (`TakePendingInterrupts req`
  returning `false` at EL0) from `Agree pollLocs` on `SLow S` pairs and `S.sinv` insensitivity to
  register/memory-preserving `choiceOcc` updates;
* `pmuInstSpec_quietChoicePair_discharged`: discharges
  `QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC)` from `Agree midLocs` on `SLow S` pairs and
  `S.sinv` insensitivity to `CycleAmbient` + `choiceOcc` writes;
* `spePre_quietChoicePair_discharged`: discharges `QuietChoicePair S (SPEPreExecution ())` from
  `Agree midLocs` on `SLow S` pairs and `S.sinv` insensitivity to `CycleAmbient` + `choiceOcc`
  writes.

Taking `∀ s s', SLow S s s' → Agree ls s.regs s'.regs` (rather than forcing `ls ⊆ S.lab.pub`
directly) allows locations in `ls ∩ CycleAmbient` (such as `_EDSCR`, `PMUEventAccumulator`,
`SPESampleEvents`) to be fixed by `S.sinv` without clashing with `CycleAmbient` secrecy (`hamb`),
while `agree_of_sub_pub` covers the `ls ⊆ S.lab.pub` case in one line.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (pollLocs midLocs takePending_false_same
  takePending_false_choice_agree pmuInstSpec_choice_agree spePre_choice_agree)
set_option autoImplicit false

/-- Any location list included in `S.lab.pub` automatically satisfies `Agree ls` on every `SLow S`
pair. -/
theorem agree_of_sub_pub {S : SLab} {ls : List Loc} (hsub : ∀ l ∈ ls, l ∈ S.lab.pub) :
    ∀ s s' : State, SLow S s s' → Agree ls s.regs s'.regs :=
  fun _ _ h l hl => h.1.regs l (hsub l hl)

/-- Discharges `TpiChoicePair S req` from `Agree pollLocs` on `SLow S` pairs, `Debug.UserCtx`,
`FEAT_TME = false`, and `S.sinv` insensitivity to `(regs, mem)`-preserving `choiceOcc` updates. -/
theorem tpiChoicePair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    {S : SLab} {req : InterruptReq}
    (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hagree : ∀ s s' : State, SLow S s s' → Agree pollLocs s.regs s'.regs)
    (hsinv : ∀ s t : State, S.sinv s → t.regs = s.regs → t.mem = s.mem → S.sinv t) :
    TpiChoicePair S req := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' h ht ht'
  have e := takePending_false_same req (huser s h.2.1) (htme s h.2.1) ht
  have e' := takePending_false_same req (huser s' h.2.2) (htme s' h.2.2) ht'
  obtain ⟨hcs, hocc⟩ := takePending_false_choice_agree req (huser s h.2.1) (huser s' h.2.2)
    (hagree s s' h) h.1.choice h.1.occ ht ht'
  exact ⟨hcs, hocc, hsinv s t h.2.1 e.1 e.2.1, hsinv s' t' h.2.2 e'.1 e'.2.1⟩

/-- Discharges `QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC)` from `Agree midLocs` on `SLow S`
pairs, `Debug.Off`, `Debug.UserCtx`, and `S.sinv` insensitivity to `CycleAmbient` + `choiceOcc`
updates. -/
theorem pmuInstSpec_quietChoicePair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s)
    (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hagree : ∀ s s' : State, SLow S s s' → Agree midLocs s.regs s'.regs)
    (hsinvAmb : ∀ s t : State, S.sinv s → t.mem = s.mem →
      Footprint.restore CycleAmbient s.regs t.regs = s.regs → S.sinv t) :
    QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  obtain ⟨_, hocc⟩ := pmuInstSpec_choice_agree (hagree s s' h) h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hmem, -, -, -, hrest⟩ :=
    hP.pmu_quiet s (hoff s h.2.1) (huser s h.2.1) PMU_EVENT_INST_SPEC
  obtain ⟨u', hu', hmem', -, -, -, hrest'⟩ :=
    hP.pmu_quiet s' (hoff s' h.2.2) (huser s' h.2.2) PMU_EVENT_INST_SPEC
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hsinvAmb s t h.2.1 hmem hrest, hsinvAmb s' t' h.2.2 hmem' hrest'⟩

/-- Discharges `QuietChoicePair S (SPEPreExecution ())` from `Agree midLocs` on `SLow S` pairs,
`Debug.Off`, and `S.sinv` insensitivity to `CycleAmbient` + `choiceOcc` updates. -/
theorem spePre_quietChoicePair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hS : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    {S : SLab}
    (hoff : ∀ s, S.sinv s → Debug.Off s)
    (hagree : ∀ s s' : State, SLow S s s' → Agree midLocs s.regs s'.regs)
    (hsinvAmb : ∀ s t : State, S.sinv s → t.mem = s.mem →
      Footprint.restore CycleAmbient s.regs t.regs = s.regs → S.sinv t) :
    QuietChoicePair S (SPEPreExecution ()) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  obtain ⟨_, hocc⟩ := spePre_choice_agree (hoff s h.2.1) (hoff s' h.2.2)
    (hagree s s' h) h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hmem, -, -, -, hrest⟩ := hS.spePre_quiet s (hoff s h.2.1)
  obtain ⟨u', hu', hmem', -, -, -, hrest'⟩ := hS.spePre_quiet s' (hoff s' h.2.2)
  rw [ht] at hu; cases hu
  rw [ht'] at hu'; cases hu'
  exact ⟨hocc, hsinvAmb s t h.2.1 hmem hrest, hsinvAmb s' t' h.2.2 hmem' hrest'⟩

end IsaWitness.Release.TwoRun
