/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
import all IsaWitness.Chip.GB10.Ld1bInactiveMask
public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Forms.Sve
set_option autoImplicit false

private theorem first_in_range (f : Nat → Bool) (n k : Nat) (i : Nat) (tail : List Nat)
    (eq : (List.range' k n).filter f = i :: tail) :
    k ≤ i ∧ i < k + n ∧ f i = true ∧ ∀ j, k ≤ j → j < i → f j = false := by
  induction n generalizing k with
  | zero => simp at eq
  | succ n ih =>
    cases h : f k
    · simp only [List.range',List.filter_cons,h,Bool.false_eq_true,ite_false] at eq
      obtain ⟨lo,hi,yes,no⟩ := ih (k+1) eq
      refine ⟨by omega,by omega,yes,?_⟩
      intro j a b
      by_cases same : j = k
      · exact same.symm ▸ h
      · exact no j (by omega) b
    · simp only [List.range',List.filter_cons,h,ite_true,List.cons.injEq] at eq
      obtain ⟨rfl,_⟩ := eq
      exact ⟨by omega,by omega,h,by intros; omega⟩

theorem sve_first_active {p : Nat} (m : BitVec p) (nz : m ≠ 0) :
    Mask.anyActive m 8 = true ∧ ∃ (i : Nat) (tail : List Nat),
      ((List.range' 0 p).filter fun j : Nat => Mask.active m 8 j) = i :: tail ∧
      i < p ∧ Mask.active m 8 i = true ∧ ∀ j : Nat, j < i → Mask.active m 8 j = false := by
  have active : Mask.anyActive m 8 = true := by
    cases h : Mask.anyActive m 8
    · exact False.elim (nz ((ld1b_inactive_mask m).mp h))
    · rfl
  refine ⟨active,?_⟩
  let f := fun j : Nat => Mask.active m 8 j
  cases eq : (List.range' 0 p).filter f with
  | nil =>
    apply False.elim
    apply nz
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have off : f j = false := by
      cases on : f j
      · rfl
      exfalso
      have mem := List.mem_filter.mpr (show j ∈ List.range' 0 p ∧ f j = true from
        ⟨by simp [List.mem_range',hj],on⟩)
      rw [eq] at mem
      cases mem
    rw [byte_bit m j hj off]
    simp
  | cons i tail =>
    obtain ⟨_,hi,on,off⟩ := first_in_range f p 0 i tail eq
    exact ⟨i,tail,rfl,by omega,on,fun j hj => off j (Nat.zero_le _) hj⟩

end IsaWitness.Chip.GB10
end
