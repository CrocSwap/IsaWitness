/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- OPEN premise: two `S`-low runs of `x` that both succeed end with equal occurrence counters and
keep the state invariant. -/
@[expose] def QuietChoicePair {α : Type} (S : SLab) (x : SailM α) : Prop :=
  ∀ (s s' t t' : State) (a b : α), SLow S s s' → x s = .ok a t → x s' = .ok b t' →
    t.choiceOcc = t'.choiceOcc ∧ S.sinv t ∧ S.sinv t'

end IsaWitness.Release.TwoRun
