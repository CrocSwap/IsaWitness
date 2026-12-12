/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A wrapped step of at most fifteen bytes constrains both endpoints,
including the offset of the destination after the wrap. -/
theorem sve_wrapped_distance {a b : BitVec 64}
    (near : (b - a).toNat ≤ 15) (wrap : b.toNat < a.toNat) :
    2 ^ 64 - 15 ≤ a.toNat ∧ b.toNat < 15 ∧
      (b - a).toNat = (2 ^ 64 - a.toNat) + b.toNat := by
  have upper := a.isLt
  rw [BitVec.toNat_sub] at near ⊢
  omega

end IsaWitness.Chip.GB10
end
