/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.Export.InstructionFacts.TwoRun
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree

/-!
# `Release.TwoRun.Bridge`: two-run facts as the Grades contract (D1634)

A `PairAt` fact from every pair of low-equivalent states is the Grades single-step contract
`TwoRunStepP` for the step relation "the computation succeeds": the observation (`gradeCycleObs`:
input PC and the write-erased event delta) is equal, and the output label gives the output policy.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- From related runs, one computation succeeds exactly when the other does. -/
theorem ok_iff_of_pairAt {er : Event → Event} {Le L' : Lab} {V : Unit → Unit → Prop}
    {m : SailM Unit} {s s' : State} (h : PairAt er Le L' V m m s s') :
    (∃ t, m s = .ok () t) ↔ (∃ t', m s' = .ok () t') := by
  unfold PairAt at h
  constructor
  · rintro ⟨t, e⟩
    rw [e] at h
    revert h
    cases m s' with
    | ok b t' => intro _; exact ⟨t', rfl⟩
    | error e t' => intro h; exact h.elim
  · rintro ⟨t', e⟩
    rw [e] at h
    revert h
    cases m s with
    | ok b t => intro _; exact ⟨t, rfl⟩
    | error e t => intro h; exact h.elim

end IsaWitness.Release.TwoRun
