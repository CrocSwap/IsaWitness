/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveInactiveMask
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open Forms.Sve Forms.Sve.Bytes
set_option autoImplicit false

private theorem scan_length (vl w : Nat) (valid : w ∈ [8,16,32,64]) :
    Sail.Int.toNatChecked (Int.ediv vl w) =
      (fdiv_int (Sail.Int.toNatChecked (Int.ediv vl 8)) (fdiv_int w 8)).toNat := by
  have div (p : Nat) (d : Int) (h : 0 ≤ d) : fdiv_int p d = (p : Int) / d := by
    simp [fdiv_int, show ¬ (p : Int) < 0 by omega, show ¬ d < 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg p)]
  rw [div _ _ (by simp at valid; rcases valid with rfl | rfl | rfl | rfl <;> decide)]
  erw [Sail.Int.toNatChecked_of_nonneg ((vl : Int) / w) (Int.ediv_nonneg (by omega) (by omega)),
    Sail.Int.toNatChecked_of_nonneg ((vl : Int) / 8) (Int.ediv_nonneg (by omega) (by omega))]
  simp at valid
  rcases valid with rfl | rfl | rfl | rfl
  · rw [show fdiv_int (↑(8 : Nat)) 8 = 1 by decide]; omega
  · rw [show fdiv_int (↑(16 : Nat)) 8 = 2 by decide]; omega
  · rw [show fdiv_int (↑(32 : Nat)) 8 = 4 by decide]; omega
  · rw [show fdiv_int (↑(64 : Nat)) 8 = 8 by decide]; omega

theorem sve_inactive_store {vl : Nat} (m : BitVec (Sail.Int.toNatChecked (Int.ediv vl 8)))
    (src : BitVec vl) (w : Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (valid : w ∈ [8,16,32,64]) (empty : Mask.anyActive m w = false) :
    store m src w (Sail.Int.toNatChecked (Int.ediv vl w)) addr acc = .done := by
  have walk_empty (n i : Nat) (bound : i + n ≤ Sail.Int.toNatChecked (Int.ediv vl w)) :
      walk (storeStep m src w addr acc) (fun _ => .done) n i () = .done := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have off := sve_inactive_mask m w empty i (by rw [← scan_length vl w valid]; omega)
      rw [walk, storeStep, off, ite_eq_right (by decide)]
      exact ih _ (by omega)
  exact walk_empty _ 0 (by omega)

end IsaWitness.Chip.GB10
end
