/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Forms.Sve.Mask.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Walk

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

theorem sve_active_zero (p : Nat) (w i : Int) : Mask.active (0 : BitVec p) w i = false := by
  have bit (j : Nat) : Sail.BitVec.access (0 : BitVec p) j = 0#1 := by
    unfold Sail.BitVec.access
    by_cases hj : j < p
    · simp [getElem!_pos, hj]
    · rw [getElem!_neg (0 : BitVec p) j hj]
      rfl
  simp only [Mask.active, Mask.atBit]
  rw [bit]
  rfl

theorem sve_anyActive_zero (p : Nat) (w : Int) : Mask.anyActive (0 : BitVec p) w = false := by
  have noHit (n : Nat) (i step : Int) :
      Mask.scan (Mask.activeIndex (0 : BitVec p) w) step n i = none := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [Mask.scan, Mask.activeIndex, sve_active_zero, Bool.false_eq_true, ite_false]
      exact ih _
  rw [Mask.anyActive]
  rw [noHit]
  rfl

theorem sve_store_zero (p : Nat) {vl : Nat} (src : BitVec vl) (w n : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) :
    store (0 : BitVec p) src w n addr acc = .done := by
  unfold store
  generalize 0 = i
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [walk, storeStep, sve_active_zero, Bool.false_eq_true, ite_false]
    exact ih _

end IsaWitness.Chip.GB10
end
