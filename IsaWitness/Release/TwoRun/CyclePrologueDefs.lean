/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- OPEN premise: two `S`-low polls that both return `false` leave equal choice state and
occurrence counters, and keep the state invariant. -/
@[expose] def TpiChoicePair (S : SLab) (req : InterruptReq) : Prop :=
  ∀ s s' t t' : State, SLow S s s' → TakePendingInterrupts req s = .ok false t →
    TakePendingInterrupts req s' = .ok false t' →
    t.choiceState = t'.choiceState ∧ t.choiceOcc = t'.choiceOcc ∧ S.sinv t ∧ S.sinv t'

end IsaWitness.Release.TwoRun
