/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleMid
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleEnd`: the cycle end `userEnd` in both runs (D1678, C6 2a.4)

`userEnd_spair`: from `SLow S` states ready for the epilogue (`CycleEpilogueReady`: no SPE
sample in flight; software step disabled when `ShouldAdvanceSS`), both runs' `userEnd` return
with the same observations (no events) and `SLow S` successors. The registers `userEndCore`
reads (`endReads`: `__ThisInstr`, `BTypeNext`, `PSTATE.BTYPE`/`IT`, `__BranchTaken`, `_PC`,
`__ThisInstrEnc`, `ShouldAdvanceIT`) are public, so both runs write the same values to `endFp`;
each public location is inside or disjoint from `endFp`. OPEN premise `QuietChoicePair S userEnd`:
the software-step bookkeeping (`SSAdvance`) may draw, so equal `choiceOcc` after the step and
`S.sinv` of the results are assumed, as for the PMU/SPE steps (dischargeable by the same
reads-frame bridge, `Release.TwoRun.CycleChoice`). Not a CT0 claim for the cycle.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (endCoreFn endFp endReads endCore_frames endCore_agree
  nonOcc userEnd_run)
set_option autoImplicit false

/-- The cycle end pairs with itself. -/
theorem userEnd_spair [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab}
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S.lab.pub)
    (hfp : ∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hocc : QuietChoicePair S (StepInt.userEnd : SailM Unit)) :
    SPairM er S Se S Eq StepInt.userEnd StepInt.userEnd := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' h
  obtain ⟨u, hu, hr, hn⟩ := userEnd_run s (hready s h.2.1)
  obtain ⟨u', hu', hr', hn'⟩ := userEnd_run s' (hready s' h.2.2)
  obtain ⟨ho, hi, hi'⟩ := hocc s s' u u' () () h hu hu'
  have L0 := IsaWitness.Forms.TwoRun.low_setRegs_pub (L := S.lab) (M := S.lab)
    (g := fun _ r => endCoreFn r) (g' := fun _ r => endCoreFn r)
    (fun _ => endCore_frames) (fun _ => endCore_frames)
    (fun a b hl => endCore_agree (fun l hl2 => hl.regs l (hreads l hl2)))
    (fun l hl => (hfp l hl).imp id (fun hw => ⟨hl, hw⟩)) (fun _ h => h)
    (fun _ h => hinvE _ h) (fun _ h => hinvE _ h) s s' h.1
  have hm : u.mem = s.mem := congrArg (fun p => p.1) hn
  have hm' : u'.mem = s'.mem := congrArg (fun p => p.1) hn'
  have he : u.events = s.events := congrArg (fun p => p.2.2.1) hn
  have he' : u'.events = s'.events := congrArg (fun p => p.2.2.1) hn'
  have hc : u.choiceState = s.choiceState := congrArg (fun p => p.2.2.2) hn
  have hc' : u'.choiceState = s'.choiceState := congrArg (fun p => p.2.2.2) hn'
  have hlow : Low S.lab u u' := by
    refine ⟨?_, by rw [hc, hc']; exact h.1.choice, ho, fun pa hp => ?_, ?_, ?_⟩
    · rw [hr, hr']; exact L0.regs
    · rw [hm, hm']; exact h.1.mem pa hp
    · rw [hr]; exact L0.inv
    · rw [hr']; exact L0.inv'
  unfold SPairAt
  rw [hu, hu']
  exact ⟨rfl, SameObs.nil he he', hlow, hi, hi'⟩

end IsaWitness.Release.TwoRun
