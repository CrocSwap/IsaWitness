/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.S3.Calls

/-! Instruction error order. -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Translate
set_option autoImplicit false

/-- Structural error-order check: a form may stop inspection after a write whose suffix is
free of calls and raises. -/
def ErrorOrder : Prog → Prop
  | .done => True
  | .setRegs _ fp k => (fp = [.bInt .SEE] ∧ ErrorOrder k) ∨ (k.Calls [] ∧ k.Raises [])
  | .bump _ k => ErrorOrder k
  | .skip _ k => ErrorOrder k
  | .peek _ k => ∀ v, ErrorOrder (k v)
  | .choose _ _ k => ∀ v, ErrorOrder (k v)
  | .test _ t e => ErrorOrder t ∧ ErrorOrder e
  | .call c k =>
      ((∀ s, ¬ PartTakenTerm (c s)) ∧ ∀ v, ErrorOrder (k v)) ∨
      ((∀ s, PartTakenTerm (c s)) ∧ ∀ v, (k v).Calls [] ∧ (k v).Raises [])
  | .raise _ => True

end IsaWitness.Std.Cycle.Proof
