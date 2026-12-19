/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue
public import IsaWitness.Release.TwoRun.CycleMid
import IsaWitness.Release.Export.SveV1.Step

/-! The interrupt poll depends on the public poll registers. Keep the PMU and SPE
choice premises explicit. Closure under arbitrary CycleAmbient writes is incompatible
with Debug.Off because the footprint includes the entire EDSCR register. -/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (pollLocs takePending_false_same
  takePending_false_choice_agree)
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

end IsaWitness.Release.TwoRun
