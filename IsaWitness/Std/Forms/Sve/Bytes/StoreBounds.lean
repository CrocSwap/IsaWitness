/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Store

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem store_bounds (vl w p : Nat) (hp : p = Sail.Int.toNatChecked (Int.ediv vl 8))
    (hw : w ∈ [8,16,32,64]) :
    Sail.Int.toNatChecked (Int.ediv vl w) * w ≤ vl ∧
      Sail.Int.toNatChecked (Int.ediv vl w) * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p := by
  have div (a b : Nat) : Sail.Int.toNatChecked (Int.ediv a b) = a / b := by
    change Sail.Int.toNatChecked ((a : Int) / b) = _
    rw [← Int.natCast_ediv]
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
  subst p
  rw [div vl w, show Sail.Int.toNatChecked (Int.ediv w 8) = w / 8 from div w 8,
    show Sail.Int.toNatChecked (Int.ediv vl 8) = vl / 8 from div vl 8]
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
  have exactSize : w / 8 * 8 = w := by
    simp at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  rw [exactSize]
  exact Nat.div_mul_le_self _ _

end IsaWitness.Std.Forms.Sve.Bytes
end
