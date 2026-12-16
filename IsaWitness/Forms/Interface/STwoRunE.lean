/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

/-!
# `Forms.Interface.STwoRunE`: error-parameterized state-invariant two-run defs (D1678)

Pure definitions for `SResRelE` / `SPairAtE` / `SProgPairE`, mirroring `SResRel` / `SPairAt` /
`SProgPair` on `.ok` while parameterizing `.error` by a post-state relation `E : State → State →
Prop` (in addition to `e = e'` and `SameObs er s t s' t'`).
-/

@[expose] public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- Error-parameterized state-invariant result relation. -/
def SResRelE {ε α β : Type} (er : Event → Event) (E : State → State → Prop) (S' : SLab)
    (V : α → β → Prop) (s s' : State) :
    EStateM.Result ε State α → EStateM.Result ε State β → Prop
  | .ok a t, .ok b t' => V a b ∧ SameObs er s t s' t' ∧ SLow S' t t'
  | .error e t, .error e' t' => e = e' ∧ SameObs er s t s' t' ∧ E t t'
  | _, _ => False

/-- Error-parameterized state-invariant pairing at `(s, s')`. -/
def SPairAtE {ε α β : Type} (er : Event → Event) (E : State → State → Prop) (S' : SLab)
    (V : α → β → Prop) (m : EStateM ε State α) (m' : EStateM ε State β) (s s' : State) : Prop :=
  SResRelE er E S' V s s' (m s) (m' s')

/-- Error-parameterized state-invariant program pairing. -/
def SProgPairE (er : Event → Event) (S : SLab) (E : State → State → Prop) (S' : SLab)
    (p q : Prog) : Prop :=
  ∀ s s', SLow S s s' → SPairAtE er E S' (fun _ _ => True) p.run q.run s s'

end IsaWitness.Forms.TwoRun
