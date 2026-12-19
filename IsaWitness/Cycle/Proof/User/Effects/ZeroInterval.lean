/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ZeroPhysicalImage

/-!
# User Lane L2 (M6 V3ZeroData): `ZeroInterval` (D1043, v10 `Cycle.Proof.ZeroInterval`)

Interval characterization of `ZeroImage` when `base + n` does not wrap 56 bits.
-/

@[expose] public noncomputable section

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Cycle.Proof.User.Effects
set_option autoImplicit false

theorem ZeroImage.interval {s t : State} {base : BitVec 56} {n : Nat}
    (z : ZeroImage base n s t) (bound : base.toNat + n ≤ 2 ^ 56) (q : Nat) :
    t.mem[q]? = if base.toNat ≤ q ∧ q < base.toNat + n then some 0#8 else s.mem[q]? := by
  have addr : ∀ i < n, (base + BitVec.ofNat 56 i).toNat = base.toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 56),
      Nat.mod_eq_of_lt (by omega)]
  split
  · have h := z.1 (q - base.toNat) (by omega)
    rw [addr _ (by omega), Nat.add_sub_of_le (by omega)] at h
    exact h
  · apply z.2.1
    intro i hi
    rw [addr _ hi]
    omega

end IsaWitness.Cycle.Proof.User.Effects
