/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

@[expose] public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- A step pairing that also carries a pair relation `R`. -/
def StepPairR (er : Event → Event) (step : State → State → Prop) (S S' : SLab)
    (R : State → State → Prop) : Prop :=
  ∀ s s' t t', SLow S s s' → R s s' → step s t → step s' t' →
    SameObs er s t s' t' ∧ SLow S' t t' ∧ R t t'

/-- `R` is kept by a step relation on related pairs. -/
def StepKeeps (step : State → State → Prop) (S : SLab) (R : State → State → Prop) : Prop :=
  ∀ s s' t t', SLow S s s' → R s s' → step s t → step s' t' → R t t'

end IsaWitness.Release.TwoRun
