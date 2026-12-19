/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

/-- Exact memory image relative to the state after translation. Physical
address addition is the same 56-bit operation as in the model. -/
def ZeroImage (base : BitVec 56) (n : Nat) (s t : State) : Prop :=
  (∀ i < n, t.mem[(base + BitVec.ofNat 56 i).toNat]? = some 0#8) ∧
  (∀ q, (∀ i < n, q ≠ (base + BitVec.ofNat 56 i).toNat) → t.mem[q]? = s.mem[q]?) ∧
  t.regs = s.regs ∧ t.tags = s.tags

end IsaWitness.Cycle.Proof.User.Effects
