/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Defs
import all IsaWitness.Std.Forms.Sve.Mask.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Mask
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

theorem scan_run {α : Type} (n : Nat) (rev : Bool) (test : Int → Option α)
    (f : Int → Unit → SailME α (ForInStep Unit)) (s : State)
    (ok : ∀ i : Int, 0 ≤ i → i < n → (f i ()) s =
      .ok (match test i with
        | some b => .error (.inr b)
        | none => .ok (.yield ())) s) :
    (forIn (m := SailME α) (direction n rev) () f) s =
      .ok (match scan test (direction n rev).step n (direction n rev).start with
        | some b => .error (.inr b)
        | none => .ok ()) s := by
  let d := direction n rev
  have aux (k : Nat) (i : Int) (le : k ≤ n) (hi : i = if rev then (k : Int)-1 else (n : Int)-k)
      (modular : (i - d.start) % d.step = 0) :
      IntRange.forIn'.loop d (fun i _ u => f i u) () i modular s =
        .ok (match scan test d.step k i with
          | some b => .error (.inr b)
          | none => .ok ()) s := by
    induction k generalizing i with
    | zero =>
      have hn : ¬ i ∈ d := by
        change ¬ ((if d.step > 0 then d.start ≤ i ∧ i ≤ d.stop else d.stop ≤ i ∧ i ≤ d.start) ∧ _)
        cases rev <;> simp [d, direction] at hi ⊢ <;> omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have bounds : 0 ≤ i ∧ i < n := by cases rev <;> simp at hi <;> omega
      have hm : i ∈ d := by
        change (if d.step > 0 then d.start ≤ i ∧ i ≤ d.stop else d.stop ≤ i ∧ i ≤ d.start) ∧ _
        refine ⟨?_, modular⟩
        cases rev <;> simp [d, direction] <;> omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm, scan]
      simp only [bind, ExceptT.bind, ExceptT.mk, EStateM.bind, ok i bounds.1 bounds.2]
      cases h : test i with
      | some b => rfl
      | none =>
        apply ih _ (by omega)
        cases rev <;> simp [d, direction] at hi ⊢ <;> omega
  exact aux n d.start (by omega) (by cases rev <;> simp [d, direction]) (by simp)

end IsaWitness.Std.Forms.Sve.Mask
end
