/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueInteger

/-! `nearest_spec` proves that `nearest` satisfies `Nearest` for every binary format.
Consecutive codes bracket the magnitude. Their midpoint and parity decide the result.
The proof uses only rational arithmetic and the encoding, independently of the processor. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false

variable (f : BinaryFormat)
theorem base_pos : 0 < f.base := Nat.two_pow_pos _
theorem base_even : f.base % 2 = 0 := by
  have hp := f.prec_ok
  unfold BinaryFormat.base
  rw [show f.precision - 1 = f.precision - 2 + 1 by omega, Nat.pow_succ]
  omega
theorem top_pos : 0 < f.top := Nat.mul_pos (by omega) (base_pos f)
theorem offset_even (k : Nat) : k * f.base % 2 = 0 := by
  rw [Nat.mul_mod, base_even, Nat.mul_zero]
theorem top_even : f.top % 2 = 0 := offset_even f _
theorem quantum_pos : 0 < f.quantum := Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem units_fields (e t : Nat) (ht : t < f.base) :
    units f (e * f.base + t) =
      if e = 0 then t else (f.base + t) * 2^(e-1) := by
  have p := base_pos f
  unfold units
  rw [Nat.mul_comm e, Nat.mul_add_div p, Nat.div_eq_of_lt ht, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem units_zero : units f 0 = 0 := by
  simpa using units_fields f 0 0 (base_pos f)

theorem grid (k q : Nat) (lo : k = 0 ∨ f.base ≤ q) (hi : q ≤ 2 * f.base) :
    units f (k * f.base + q) = q * 2^k := by
  have p := base_pos f
  by_cases h : q < f.base
  · have : k = 0 := by omega
    rw [units_fields f k q h, this]; simp
  by_cases e : q = 2 * f.base
  · rw [show k * f.base + q = (k+2) * f.base + 0 by rw [Nat.add_mul]; omega,
      units_fields f _ _ p, ite_eq_right (by omega), Nat.add_zero, show k+2-1 = k+1 by omega,
      Nat.pow_succ, e, Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc]
  · rw [show k * f.base + q = (k+1) * f.base + (q - f.base) by rw [Nat.succ_mul]; omega,
      units_fields f _ _ (by omega), ite_eq_right (by omega), Nat.add_sub_of_le (by omega),
      Nat.add_sub_cancel]

theorem has_grid (m : Nat) :
    ∃ k q, (k = 0 ∨ f.base ≤ q) ∧ q < 2 * f.base ∧ m = k * f.base + q := by
  have p := base_pos f
  have h := Nat.mod_lt m p
  have eq := Nat.div_add_mod m f.base
  rw [Nat.mul_comm] at eq
  cases e : m / f.base with
  | zero => rw [e, Nat.zero_mul] at eq; exact ⟨0, m, Or.inl rfl, by omega, by simp⟩
  | succ k =>
    rw [e, Nat.succ_mul] at eq
    exact ⟨k, f.base + m % f.base, Or.inr (by omega), by omega, by omega⟩

theorem size_step (m : Nat) : size f m < size f (m+1) := by
  obtain ⟨k,q,lo,hi,rfl⟩ := has_grid f m
  apply Rat.mul_lt_mul_of_pos_right _ (quantum_pos f)
  rw [Rat.natCast_lt_natCast, Nat.add_assoc, grid f k q lo (by omega),
    grid f k (q+1) (by omega) (by omega), Nat.succ_mul]
  have := Nat.two_pow_pos k
  omega

theorem size_lt {m n : Nat} (h : m < n) : size f m < size f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : m = n
    · subst m; exact size_step f n
    · have a := ih (by omega); have b := size_step f n; grind

theorem size_le {m n : Nat} (h : m ≤ n) : size f m ≤ size f n := by
  rcases Nat.eq_or_lt_of_le h with rfl|lt
  · exact Rat.le_refl
  · exact Rat.le_of_lt (size_lt f lt)

theorem size_zero : size f 0 = 0 := by
  rw [size, units_zero]; exact Rat.zero_mul _
theorem size_nonneg (m : Nat) : 0 ≤ size f m := by
  rw [← size_zero f]; exact size_le f (Nat.zero_le _)

theorem limit_bounds : size f (f.top - 1) < limit f ∧ limit f < size f f.top := by
  have p := top_pos f
  have h := size_lt f (show f.top - 1 < f.top by omega)
  unfold limit
  grind

theorem absolute_nonneg (x : Rat) : 0 ≤ absolute x := by unfold absolute; split <;> grind

theorem distance_same_sign (x y : Rat) (s : Bool) (h : x ≠ 0 → s = decide (x < 0)) :
    distance x (if s then -y else y) = distance (absolute x) y := by
  by_cases hx : x = 0
  · subst x; cases s <;> unfold distance absolute <;> grind
  · rw [h hx]; unfold distance absolute; simp only [decide_eq_true_eq]; grind

theorem distance_lower_bound (x y : Rat) (s : Bool) (hy : 0 ≤ y) :
    distance (absolute x) y ≤ distance x (if s then -y else y) ∧
    (distance (absolute x) y = distance x (if s then -y else y) → x ≠ 0 →
      (if s then -y else y) = (if decide (x < 0) then -y else y)) := by
  unfold distance absolute
  simp only [decide_eq_true_eq]
  cases s <;> grind

/-- Give a code the sign of the input. -/
def candidate (x : Rat) (m : Nat) (h : m ≤ f.top) : Encoding f :=
  ⟨decide (x < 0), m, by have := base_pos f; omega⟩

/-- Among finite codes this one minimizes distance and is even on a tie. -/
def Best (X : Rat) (m : Nat) : Prop :=
  m < f.top ∧ ∀ n, n < f.top →
    distance X (size f m) ≤ distance X (size f n) ∧
    (m ≠ n → distance X (size f m) = distance X (size f n) → m % 2 = 0)

theorem best_of_nearest {x : Rat} {r : Encoding f} (h : Nearest f x r) (hx : absolute x < limit f) :
    Best f (absolute x) r.code := by
  obtain ⟨sg, fin⟩ := h
  rw [ite_eq_left hx] at fin
  refine ⟨fin.1, fun n hn => ?_⟩
  have g := fin.2 (candidate f x n (by omega)) hn
  unfold Encoding.value candidate at g
  simp only at g
  rw [distance_same_sign x _ _ sg, distance_same_sign x _ _ (fun _ => rfl)] at g
  refine ⟨g.1, fun ne => g.2 ?_⟩
  have a := size_nonneg f n
  have b := size_nonneg f r.code
  have e : size f n ≠ size f r.code := by
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact Rat.ne_of_gt (size_lt f lt)
    · exact fun eq => Rat.ne_of_gt (size_lt f gt) eq.symm
  split <;> split <;> grind

theorem best_unique (X : Rat) {m n : Nat} (a : Best f X m) (b : Best f X n) : m = n := by
  suffices ∀ i j, Best f X i → Best f X j → i < j → False by
    have a1 := this m n a b
    have a2 := this n m b a
    by_cases h : m = n
    · exact h
    · rcases Nat.lt_or_gt_of_ne h with u|u
      · exact False.elim (a1 u)
      · exact False.elim (a2 u)
  intro i j hi hj lt
  obtain ⟨p, pe⟩ := hi.2 j hj.1
  obtain ⟨q, qe⟩ := hj.2 i hi.1
  have eq := Rat.le_antisymm p q
  have ei := pe (by omega) eq
  have ej := qe (by omega) eq.symm
  have mid : i + 1 < j := by omega
  have u := size_step f i
  have v := size_lt f mid
  have t := (hi.2 (i+1) (Nat.lt_trans mid hj.1)).1
  unfold distance absolute at eq t
  grind

/-- Any two nearest encodings agree on their magnitude, even at zero. -/
theorem nearest_codes {x : Rat} {r s : Encoding f} (h : Nearest f x r) (g : Nearest f x s) :
    r.code = s.code := by
  by_cases hx : absolute x < limit f
  · exact best_unique f _ (best_of_nearest f h hx) (best_of_nearest f g hx)
  · have u := h.2; have v := g.2; rw [ite_eq_right hx] at u v; exact u.trans v.symm

theorem nearest_of_best (x : Rat) (r : Encoding f) (sg : x ≠ 0 → r.neg = decide (x < 0))
    (hx : absolute x < limit f) (b : Best f (absolute x) r.code) : Nearest f x r := by
  refine ⟨sg, ?_⟩
  rw [ite_eq_left hx]
  refine ⟨b.1, fun s hs => ?_⟩
  obtain ⟨p, tie⟩ := b.2 s.code hs
  obtain ⟨q, e⟩ := distance_lower_bound x _ s.neg (size_nonneg f s.code)
  unfold Encoding.value
  rw [distance_same_sign x _ _ sg]
  refine ⟨by grind, fun ne de => tie ?_ (by grind)⟩
  intro h
  rw [h] at ne
  by_cases z : x = 0
  · subst x
    have eq : distance (absolute 0) (size f s.code) = distance (absolute 0) (size f 0) := by
      have a := (b.2 0 (top_pos f)).1
      rw [h] at a
      have nn := size_nonneg f s.code
      rw [size_zero] at a ⊢
      unfold distance absolute at a ⊢
      grind
    rw [size_zero] at eq
    have nn := size_nonneg f s.code
    unfold distance absolute at eq
    grind
  · rw [sg z] at ne
    exact ne (e (by grind) z)

theorem local_best (X : Rat) (i : Nat) (lo : size f i ≤ X) (hi : X ≤ size f (i+1))
    (fin : closer f X i < f.top) : Best f X (closer f X i) := by
  refine ⟨fin, fun n _ => ?_⟩
  have side : n < i ∨ n = i ∨ n = i+1 ∨ i+1 < n := by omega
  have h1 : n < i → size f n < size f i := size_lt f
  have h2 : i+1 < n → size f (i+1) < size f n := size_lt f
  unfold closer upper distance absolute
  rcases side with h|rfl|rfl|h
  · have := h1 h; grind
  · grind
  · grind
  · have := h2 h; grind

theorem closer_finite (X : Rat) (i : Nat) (lo : size f i ≤ X) (hi : X ≤ size f (i+1)) :
    closer f X i < f.top ↔ X < limit f := by
  have p := top_pos f
  obtain ⟨l,u⟩ := limit_bounds f
  by_cases a : i+1 < f.top
  · have := size_le f (show i+1 ≤ f.top-1 by omega)
    have hx : X < limit f := by grind
    simp only [hx, iff_true]; unfold closer; split <;> omega
  by_cases b : f.top ≤ i
  · have := size_le f b
    have hx : ¬ X < limit f := by grind
    simp only [hx, iff_false]; unfold closer; split <;> omega
  have eq : i+1 = f.top := by omega
  have odd : i%2 = 1 := by have := top_even f; omega
  have mid : limit f = (size f i + size f (i+1)) / 2 := by
    unfold limit
    rw [show f.top-1 = i by omega, eq]
  have d : upper f X i ↔ ¬ X < limit f := by
    unfold upper
    rw [mid]
    clear lo hi l u
    generalize size f i = a
    generalize size f (i+1) = b
    grind
  unfold closer
  split
  · rename_i h; exact iff_of_false (by omega) (d.mp h)
  · rename_i h; exact iff_of_true (by omega) (Classical.byContradiction (fun a => h (d.mpr a)))

/-- It suffices to compare two adjacent magnitudes that enclose the input magnitude. -/
theorem bracket_nearest (x : Rat) (i : Nat) (lo : size f i ≤ absolute x)
    (hi : absolute x ≤ size f (i+1)) (r : Encoding f) (sg : x ≠ 0 → r.neg = decide (x < 0))
    (code : r.code = min (closer f (absolute x) i) f.top) : Nearest f x r := by
  have pf := closer_finite f _ i lo hi
  by_cases h : absolute x < limit f
  · apply nearest_of_best f x r sg h
    rw [code, Nat.min_eq_left (Nat.le_of_lt (pf.mpr h))]
    exact local_best f _ i lo hi (pf.mpr h)
  · refine ⟨sg, ?_⟩
    rw [ite_eq_right h, code, Nat.min_eq_right (Nat.le_of_not_lt (fun t => h (pf.mp t)))]

theorem log_bounds (n t : Nat) (hn : 0 < n) :
    (n.log2-t = 0 ∨ 2^t ≤ n / 2^(n.log2-t)) ∧ n / 2^(n.log2-t) < 2 * 2^t := by
  have p := Nat.two_pow_pos (n.log2-t)
  have l := Nat.log2_self_le (show n ≠ 0 by omega)
  have u : n < 2^(n.log2+1) := Nat.lt_log2_self
  constructor
  · by_cases h : n.log2 ≤ t
    · exact Or.inl (by omega)
    · right; rw [Nat.le_div_iff_mul_le p, ← Nat.pow_add, show t+(n.log2-t) = n.log2 by omega]; exact l
  · rw [Nat.div_lt_iff_lt_mul p, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (by omega))

theorem lower_index (f : BinaryFormat) (n : Nat) :
    let k := n.log2 - (f.precision - 1)
    let i := k * f.base + n / 2^k
    units f i ≤ n ∧ n < units f (i+1) := by
  intro k i
  have b : (k = 0 ∨ f.base ≤ n / 2^k) ∧ n / 2^k < 2 * f.base := by
    by_cases z : n = 0
    · have p := base_pos f
      subst n; simp [k, Nat.log2_zero]; omega
    exact log_bounds n _ (by omega)
  have p := Nat.two_pow_pos k
  unfold i
  rw [grid f k _ b.1 (Nat.le_of_lt b.2), Nat.add_assoc,
    grid f k (n / 2^k + 1) (by omega) (by omega)]
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)⟩

theorem scale_floor (y d : Rat) (hy : 0 ≤ y) (hd : 0 < d) (a b : Nat)
    (h : a ≤ (y/d).floor.toNat ∧ (y/d).floor.toNat < b) :
    (a : Rat) * d ≤ y ∧ y ≤ (b : Rat) * d := by
  have nn : 0 ≤ (y/d).floor := by
    apply Rat.le_floor_iff.mpr
    rw [Rat.div_def]; exact Rat.mul_nonneg hy (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  have l := Rat.le_floor_iff.mp (show (a : Int) ≤ (y/d).floor by omega)
  have u := Rat.floor_lt_iff.mp (show (y/d).floor < (b : Int) by omega)
  rw [Rat.intCast_natCast] at l u
  have e : y/d*d = y := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hd), Rat.mul_one]
  have g := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt hd)
  have j := Rat.mul_lt_mul_of_pos_right u hd
  rw [e] at g j
  exact ⟨g,Rat.le_of_lt j⟩

/-- The computed encoding rounds to nearest with ties to even, including at overflow. -/
theorem nearest_spec (f : BinaryFormat) (x : Rat) : Nearest f x (nearest f x) := by
  obtain ⟨l,u⟩ := scale_floor _ _ (absolute_nonneg x) (quantum_pos f) _ _
    (lower_index f (absolute x / f.quantum).floor.toNat)
  exact bracket_nearest f x _ l u _ (fun _ => rfl) rfl

end IsaWitness.Release.Export.FpValue
end
