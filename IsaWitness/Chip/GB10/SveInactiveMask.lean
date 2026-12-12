/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Forms.Sve
set_option autoImplicit false

private theorem scan_inactive {p : Nat} (m : BitVec p) (w : Int) (n : Nat)
    (empty : (Mask.scan (Mask.activeIndex m w) (-1) n ((n : Int) - 1)).getD (-1) < 0) :
    ∀ i : Nat, i < n → Mask.active m w i = false := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [show ((n+1 : Nat) : Int) - 1 = n by omega, Mask.scan] at empty
    have off : Mask.active m w n = false := by
      cases h : Mask.active m w n
      · rfl
      · simp only [Mask.activeIndex, h, ite_true, Option.getD] at empty
        omega
    simp only [Mask.activeIndex, off, Bool.false_eq_true, ite_false] at empty
    intro i hi
    by_cases eq : i = n
    · subst i; exact off
    · exact ih empty i (by omega)

/-- Even when ignored predicate bits are set, a failed reverse scan rules
out every element in the architectural scan range. -/
theorem sve_inactive_mask {p : Nat} (m : BitVec p) (w : Int)
    (empty : Mask.anyActive m w = false) :
    ∀ i : Nat, i < (fdiv_int p (fdiv_int w 8)).toNat → Mask.active m w i = false := by
  apply scan_inactive
  unfold Mask.anyActive at empty
  exact Int.lt_of_not_ge (of_decide_eq_false empty)

end IsaWitness.Chip.GB10
end
