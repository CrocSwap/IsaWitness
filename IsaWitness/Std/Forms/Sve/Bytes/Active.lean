/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Active
import IsaWitness.Std.Forms.Sve.Mask.Predicate

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem active_run {p : Nat} (mask : BitVec p) (w i : Nat) (s : State)
    (valid : w ∈ [8,16,32,64])
    (lim : (i + 1) * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p) :
    ActivePredicateElement mask i w s = .ok (Mask.active mask w i) s := by
  have hw : (w : Int) ∈ [8,16,32,64] := by simp at valid ⊢; omega
  apply (Mask.predicate_run mask w i s hw _).1
  simp at valid
  rcases valid with rfl | rfl | rfl | rfl
  · rw [show Sail.Int.toNatChecked (Int.ediv (8 : Nat) 8) = 1 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (8 : Nat)) 8 = 1 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (16 : Nat) 8) = 2 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (16 : Nat)) 8 = 2 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (32 : Nat) 8) = 4 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (32 : Nat)) 8 = 4 by decide]
    omega
  · rw [show Sail.Int.toNatChecked (Int.ediv (64 : Nat) 8) = 8 by decide] at lim
    rw [show Int.ediv (Sail.Int.toNatChecked (64 : Nat)) 8 = 8 by decide]
    omega

end IsaWitness.Std.Forms.Sve.Bytes
end
