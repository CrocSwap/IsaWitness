/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Sail

/-!
# Algebraic consequences of `SailReal.Laws` (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws


variable {R : Type} [Sail.SailReal R] [Laws R]

-- CORE: derive real-field cancellation and positivity from the model's operation laws.
theorem zero_add (a : R) : add zero a = a := (Laws.add_comm _ _).trans (Laws.add_zero _)

theorem add_cancel_left {a b c : R} (h : add a b = add a c) : b = c := by
  have e := congrArg (add (neg a)) h
  simp only [← Laws.add_assoc, show add (neg a) a = zero from
    (Laws.add_comm _ _).trans (Laws.add_neg _), zero_add] at e
  exact e

theorem neg_unique {a b : R} (h : add a b = zero) : b = neg a :=
  add_cancel_left (h.trans (Laws.add_neg a).symm)

theorem neg_neg (a : R) : neg (neg a) = a :=
  (neg_unique ((Laws.add_comm _ _).trans (Laws.add_neg a))).symm

theorem neg_zero : neg (zero : R) = zero :=
  (neg_unique (Laws.add_zero zero)).symm

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : mul a zero = add (mul a zero) (mul a zero) := calc
    _ = mul a (add zero zero) := congrArg (mul a) (Laws.add_zero zero).symm
    _ = _ := Laws.mul_add _ _ _
  exact (add_cancel_left ((Laws.add_zero _).trans h)).symm

theorem zero_mul (a : R) : mul zero a = zero := (Laws.mul_comm _ _).trans (mul_zero _)

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) :=
  neg_unique ((Laws.mul_add a b (neg b)).symm.trans
    ((congrArg (mul a) (Laws.add_neg b)).trans (mul_zero a)))

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [Laws.mul_comm (neg a) b, mul_neg, Laws.mul_comm b a]

theorem mul_neg_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [mul_neg, neg_mul, neg_neg]

theorem sub_nonneg {a b : R} (h : le a b = true) : le zero (sub b a) = true := by
  have e := Laws.add_le_add_left a b (neg a) h
  rw [Laws.add_comm (neg a) a, Laws.add_neg, Laws.add_comm (neg a) b] at e
  exact e

theorem le_of_sub_nonneg {a b : R} (h : le zero (sub b a) = true) : le a b = true := by
  have e := Laws.add_le_add_left zero (sub b a) a h
  rw [Laws.add_zero] at e
  show le a b = true
  have cancel : add a (sub b a) = b := by
    unfold sub
    rw [Laws.add_comm a, Laws.add_assoc, Laws.add_comm (neg a) a, Laws.add_neg, Laws.add_zero]
  rwa [cancel] at e

private theorem not_true_eq (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide

theorem not_le_iff_lt {a b : R} : le b a = false ↔ lt a b = true := by
  rw [Laws.lt_iff, Bool.and_eq_true, not_true_eq]
  constructor
  · intro h
    rcases Laws.le_total a b with hab | hba
    · exact ⟨hab, h⟩
    · simp [h] at hba
  · exact And.right

theorem one_not_le_zero : le (one : R) zero = false := by
  cases h : le (one : R) zero
  · rfl
  have hn : le zero (neg (one : R)) = true := by
    simpa only [sub, zero_add] using sub_nonneg h
  have hnn := Laws.mul_nonneg _ _ hn hn
  rw [mul_neg_neg, Laws.mul_one] at hnn
  exact False.elim (Laws.zero_ne_one (Laws.le_antisymm zero one hnn h))

theorem one_pos : lt (zero : R) one = true := not_le_iff_lt.mp one_not_le_zero

theorem mul_le_mul_left {a b c : R} (h : le a b = true) (hc : le zero c = true) :
    le (mul c a) (mul c b) = true := by
  apply le_of_sub_nonneg
  simpa only [sub, ← mul_neg, ← Laws.mul_add] using Laws.mul_nonneg c (sub b a) hc (sub_nonneg h)

theorem mul_cancel_left {a b c : R} (hc : c ≠ zero) (h : mul c a = mul c b) : a = b := by
  have e := congrArg (mul (inv c)) h
  rw [← Laws.mul_assoc, ← Laws.mul_assoc, Laws.mul_comm (inv c) c, Laws.mul_inv _ hc] at e
  rwa [Laws.mul_comm one a, Laws.mul_comm one b, Laws.mul_one, Laws.mul_one] at e

theorem mul_lt_mul_left {a b c : R} (h : lt a b = true) (hc : lt zero c = true) :
    lt (mul c a) (mul c b) = true := by
  rw [Laws.lt_iff, Bool.and_eq_true, not_true_eq] at h hc ⊢
  have forward := mul_le_mul_left h.1 hc.1
  refine ⟨forward, ?_⟩
  cases reverse : le (mul c b) (mul c a)
  · rfl
  have nzero : c ≠ zero := by
    intro eq
    rw [eq, Laws.le_refl] at hc
    simp at hc
  have same := mul_cancel_left nzero (Laws.le_antisymm _ _ forward reverse)
  rw [same, Laws.le_refl] at h
  simp at h

theorem le_of_lt {a b : R} (h : lt a b = true) : le a b = true := by
  rw [Laws.lt_iff, Bool.and_eq_true] at h
  exact h.1

theorem zero_le_one : le (zero : R) one = true := le_of_lt one_pos

theorem add_lt_add_left {a b c : R} (h : lt a b = true) :
    lt (add c a) (add c b) = true := by
  rw [Laws.lt_iff, Bool.and_eq_true, not_true_eq] at h ⊢
  have forward := Laws.add_le_add_left _ _ c h.1
  refine ⟨forward, ?_⟩
  cases reverse : le (add c b) (add c a)
  · rfl
  have same := add_cancel_left (Laws.le_antisymm _ _ forward reverse)
  rw [same, Laws.le_refl] at h
  simp at h

theorem ofInt_neg (n : Int) : ofInt (-n) = neg (ofInt n : R) := by
  apply neg_unique
  rw [← Laws.ofInt_add, show n + -n = 0 by omega]

theorem ofInt_sub (a b : Int) : ofInt (a - b) = (sub (ofInt a) (ofInt b) : R) := by
  rw [Int.sub_eq_add_neg, Laws.ofInt_add, ofInt_neg]

theorem ofNat_nonneg (n : Nat) : le (zero : R) (ofInt n) = true := by
  induction n with
  | zero => exact Laws.le_refl _
  | succ n ih =>
    have next := Laws.add_le_add_left zero one (ofInt n) (zero_le_one (R := R))
    rw [Laws.add_zero, ← Laws.ofInt_add] at next
    exact Laws.le_trans _ _ _ ih next

theorem ofNat_pos (n : Nat) : lt (zero : R) (ofInt (n + 1 : Nat)) = true := by
  have current := ofNat_nonneg (R := R) n
  have next := add_lt_add_left (c := (ofInt (n : Int) : R)) (one_pos (R := R))
  rw [Laws.add_zero, ← Laws.ofInt_add] at next
  rw [Laws.lt_iff, Bool.and_eq_true, not_true_eq] at next ⊢
  refine ⟨Laws.le_trans _ _ _ current next.1, ?_⟩
  cases h : le (ofInt (n + 1 : Nat)) (zero : R)
  · rfl
  have bad := Laws.le_trans _ _ _ h current
  have bad' : le (ofInt ((n : Int) + 1) : R) (ofInt (n : Int)) = true := bad
  rw [bad'] at next
  simp at next

theorem ofInt_le_of_le {a b : Int} (h : a ≤ b) : le (ofInt a : R) (ofInt b) = true := by
  apply le_of_sub_nonneg
  rw [← ofInt_sub, ← Int.toNat_of_nonneg (show 0 ≤ b - a by omega)]
  exact ofNat_nonneg (b - a).toNat

theorem ofInt_lt_of_lt {a b : Int} (h : a < b) : lt (ofInt a : R) (ofInt b) = true := by
  have nonneg : 0 ≤ b - a - 1 := by omega
  have shape : b = a + (((b - a - 1).toNat + 1 : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_one, Int.toNat_of_nonneg nonneg]
    omega
  have ordered := add_lt_add_left (c := (ofInt a : R)) (ofNat_pos (R := R) (b - a - 1).toNat)
  rw [Laws.add_zero, ← Laws.ofInt_add, ← shape] at ordered
  exact ordered

theorem pos_ne_zero {a : R} (h : lt zero a = true) : a ≠ zero := by
  intro same
  rw [same, Laws.lt_iff, Laws.le_refl] at h
  simp at h

theorem mul_pos {a b : R} (ha : lt zero a = true) (hb : lt zero b = true) :
    lt zero (mul a b) = true := by
  simpa only [mul_zero] using mul_lt_mul_left hb ha

theorem inv_pos {a : R} (ha : lt zero a = true) : lt zero (inv a) = true := by
  apply not_le_iff_lt.mp
  cases h : le (inv a) zero
  · rfl
  have ml := mul_le_mul_left h (le_of_lt ha)
  rw [Laws.mul_inv _ (pos_ne_zero ha), mul_zero, one_not_le_zero] at ml
  cases ml

theorem inv_mul {a b : R} (ha : a ≠ zero) (hb : b ≠ zero) :
    inv (mul a b) = mul (inv a) (inv b) := by
  have pair (c d : R) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
    rw [Laws.mul_assoc a, ← Laws.mul_assoc b c, Laws.mul_comm b c,
      Laws.mul_assoc c b d, ← Laws.mul_assoc a]
  have product : mul (mul a b) (mul (inv a) (inv b)) = one := by
    rw [pair, Laws.mul_inv a ha, Laws.mul_inv b hb, Laws.mul_one]
  have hn : mul a b ≠ zero := by
    intro h
    rw [h, zero_mul] at product
    exact Laws.zero_ne_one product
  exact mul_cancel_left hn ((Laws.mul_inv _ hn).trans product.symm)

theorem mul_le_left_cancel {a b c : R} (hc : lt zero c = true)
    (h : le (mul c a) (mul c b) = true) : le a b = true := by
  cases order : le a b
  · have reverse := mul_lt_mul_left (not_le_iff_lt.mp order) hc
    have opposite := not_le_iff_lt.mpr reverse
    rw [h] at opposite
    cases opposite
  · rfl

theorem mul_lt_left_cancel {a b c : R} (hc : lt zero c = true)
    (h : lt (mul c a) (mul c b) = true) : lt a b = true := by
  apply not_le_iff_lt.mp
  cases order : le b a
  · rfl
  have reverse := mul_le_mul_left order (le_of_lt hc)
  have opposite := not_le_iff_lt.mpr h
  rw [reverse] at opposite
  cases opposite

theorem mul_rotate (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← Laws.mul_assoc, Laws.mul_comm a b, Laws.mul_assoc]

theorem neg_ne_zero {a : R} (h : a ≠ zero) : neg a ≠ zero := by
  intro e
  apply h
  have f := congrArg (neg : R → R) e
  rwa [neg_neg, neg_zero] at f

theorem inv_neg {a : R} (h : a ≠ zero) : inv (neg a) = neg (inv a) := by
  apply mul_cancel_left (neg_ne_zero h)
  rw [Laws.mul_inv _ (neg_ne_zero h), mul_neg_neg, Laws.mul_inv _ h]

/-- The memoryless numerical magnitude operation used by FPRound. -/
theorem abs_positive {a : R} (h : a ≠ zero) : lt zero (abs a) = true := by
  unfold abs
  cases sign : lt a zero
  · have forward : le zero a = true := by
      cases e : le zero a
      · have below := not_le_iff_lt.mp e
        rw [sign] at below
        cases below
      · rfl
    have reverse : le a zero = false := by
      cases e : le a zero
      · rfl
      · exact False.elim (h (Laws.le_antisymm _ _ e forward))
    have hc := not_le_iff_lt.mp reverse
    simpa [sign] using hc
  · have order := add_lt_add_left (c := neg a) sign
    rw [Laws.add_comm (neg a) a, Laws.add_neg, Laws.add_zero] at order
    simpa [sign] using order


end IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
