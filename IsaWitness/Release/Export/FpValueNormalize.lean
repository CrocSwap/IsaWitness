/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueNearest
public import IsaWitness.Release.Export.FpValueUnpack

/-! The normalization loops preserve the magnitude and put the significand between one and two.
The residual after scaling decides which neighbour is closest. This calculation precedes
rounding with FPCR = 0 and makes no claim about FPSR. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false

open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
theorem residual (a b x q e d : Rat) (p : 0 < d) (lo : 0 ≤ e) (hi : e < 1)
    (ha : a = q*d) (hb : b = (q+1)*d) (hx : x = (q+e)*d) :
    a ≤ x ∧ x ≤ b ∧ (a+b < 2*x ↔ (2 : Rat)⁻¹ < e) ∧ (2*x = a+b ↔ e = (2 : Rat)⁻¹) := by
  have np := Rat.le_of_lt p
  have l := Rat.mul_nonneg lo np
  have u := Rat.mul_lt_mul_of_pos_right hi p
  have g : 2*e*d > 1*d ↔ (2 : Rat)⁻¹ < e := by
    constructor
    · intro h
      apply Rat.not_le.mp
      intro h'
      have := Rat.mul_le_mul_of_nonneg_right (show 2*e ≤ 1 by grind) np
      grind
    · intro h
      exact Rat.mul_lt_mul_of_pos_right (by grind) p
  have j : 2*e*d = 1*d ↔ e = (2 : Rat)⁻¹ := by
    constructor
    · intro h
      have nz := Rat.ne_of_gt p
      grind
    · intro h; grind
  grind

variable (f : BinaryFormat)
theorem grid_size (k q : Nat) (lo : k = 0 ∨ f.base ≤ q) (hi : q ≤ 2 * f.base) :
    size f (k * f.base + q) = (q : Rat) * (2^k * f.quantum) := by
  rw [size, grid f k q lo hi, Rat.natCast_mul, cast_two_pow, Rat.mul_assoc]

/-- Increase the significand when the residual exceeds half a step or breaks an odd tie. -/
def increment (q : Nat) (e : Rat) := (2 : Rat)⁻¹ < e ∨ (e = (2 : Rat)⁻¹ ∧ q%2 = 1)
instance (q : Nat) (e : Rat) : Decidable (increment q e) := by unfold increment; infer_instance
/-- Combine the exponent offset with the rounded significand. -/
def rounded (f : BinaryFormat) (k q : Nat) (e : Rat) :=
  k * f.base + (if increment q e then q+1 else q)

/-- Rounding the significand by its fractional part selects the nearest encoding. -/
theorem grid_nearest (x : Rat) (k q : Nat) (e : Rat) (lo : k = 0 ∨ f.base ≤ q)
    (hi : q < 2 * f.base) (el : 0 ≤ e) (eu : e < 1)
    (hx : absolute x = ((q : Rat) + e) * (2^k * f.quantum))
    (r : Encoding f) (sg : r.neg = decide (x < 0))
    (c : r.code = min (rounded f k q e) f.top) : Nearest f x r := by
  have hb : size f (k*f.base + q + 1) = ((q : Rat)+1)*(2^k*f.quantum) := by
    rw [Nat.add_assoc, grid_size f k (q+1) (by omega) (by omega), Rat.natCast_add]; rfl
  obtain ⟨a,b,g,j⟩ := residual _ _ _ _ _ _ (Rat.mul_pos (two_pow_pos k) (quantum_pos f))
    el eu (grid_size f k q lo (by omega)) hb hx
  apply bracket_nearest f x _ a b r (fun _ => sg)
  have par : (k*f.base+q)%2 = q%2 := by have := offset_even f k; omega
  have h : upper f (absolute x) (k*f.base+q) ↔ increment q e := by
    unfold upper increment
    rw [g, j, par]
  rw [c]
  unfold rounded closer
  by_cases t : increment q e
  · rw [ite_eq_left t, ite_eq_left (h.mpr t), Nat.add_assoc]
  · rw [ite_eq_right t, ite_eq_right (fun a => t (h.mp a))]

/-- A terminating loop preserves its invariant and leaves its condition false. -/
theorem iterateWhile_inv {α} (c : α → Bool) (adv : α → α) (I : α → Prop)
    (step : ∀ v, I v → c v = true → I (adv v)) :
    ∀ fuel v w, iterateWhile c adv fuel v = some w → I v → I w ∧ c w = false := by
  intro fuel
  induction fuel with
  | zero => intro v w h; cases h
  | succ n ih =>
    intro v w h hv
    rw [iterateWhile] at h
    split at h
    · exact ih _ _ h (step v hv ‹_›)
    · cases h; exact ⟨hv, by cases hc : c v with | false => rfl | true => exact absurd hc ‹_›⟩

/-- The significand and exponent represent `X` using only natural powers. -/
def Scaled (X : Rat) (v : Int × Rat) : Prop :=
  0 < v.2 ∧ ∃ i j : Nat, v.1 = (i : Int) - j ∧ v.2 * 2 ^ i = X * 2 ^ j

theorem scaled_left {X v} (h : Scaled X v) : Scaled X (leftAdvance v) := by
  obtain ⟨p, i, j, he, hv⟩ := h
  refine ⟨?_, i, j + 1, ?_, ?_⟩
  · show (0 : Rat) < v.2 * 2
    grind
  · show v.1 - 1 = _
    omega
  · show v.2 * 2 * 2 ^ i = X * 2 ^ (j + 1)
    rw [Rat.pow_succ]; grind

theorem scaled_right {X v} (h : Scaled X v) : Scaled X (rightAdvance v) := by
  obtain ⟨p, i, j, he, hv⟩ := h
  refine ⟨?_, i + 1, j, ?_, ?_⟩
  · show (0 : Rat) < v.2 * (2 : Rat)⁻¹
    grind
  · show v.1 + 1 = _
    omega
  · show v.2 * (2 : Rat)⁻¹ * 2 ^ (i + 1) = X * 2 ^ j
    rw [Rat.pow_succ]; grind

theorem right_props {x : Rat} (input : RoundInput x) (X : Rat) (hX : 0 < X)
    (habs : (if x < 0 then -x else x) = X) :
    Scaled X (input.right 0) ∧ 1 ≤ (input.right 0).2 ∧ (input.right 0).2 < 2 := by
  have start : Scaled X ((0 : Int), if decide (x < 0) = true then -x else x) := by
    simp only [decide_eq_true_eq, habs]
    exact ⟨hX, 0, 0, rfl, rfl⟩
  have l := iterateWhile_inv leftCondition leftAdvance (Scaled X) (fun v h _ => scaled_left h)
    _ _ _ (input.left_eq 0) start
  have l1 : 1 ≤ (input.left 0).2 := by
    have := l.2
    change decide ((input.left 0).2 < 1) = false at this
    simpa [Rat.not_lt] using this
  have req : iterateWhile rightCondition rightAdvance 1048576 (input.left 0) = some (input.right 0) :=
    Option.eq_some_of_isSome (input.right_isSome 0)
  have r := iterateWhile_inv rightCondition rightAdvance (fun v => Scaled X v ∧ 1 ≤ v.2)
    (fun v h c => ⟨scaled_right h.1, by
      change decide ((2 : Rat) ≤ v.2) = true at c
      have c := of_decide_eq_true c
      show (1 : Rat) ≤ v.2 * (2 : Rat)⁻¹
      grind⟩) _ _ _ req ⟨l.1, l1⟩
  refine ⟨r.1.1, r.1.2, ?_⟩
  have := r.2
  change decide ((2 : Rat) ≤ (input.right 0).2) = false at this
  simpa [Rat.not_le] using this

theorem shift_identity (m X : Rat) (i j d k L : Nat)
    (a : m * 2 ^ i = X * 2 ^ j) (b : i + d + L = j + k) :
    X = m * (2^d)⁻¹ * 2^k * (2^L)⁻¹ := by
  have t : m * 2 ^ j * 2^k = X * 2 ^ j * 2^d * 2^L := by
    rw [Rat.mul_assoc m, ← pow_add', ← b, pow_add', pow_add', ← Rat.mul_assoc,
      ← Rat.mul_assoc, a]
  have p := two_pow_ne j
  have u := two_pow_ne d
  have v := two_pow_ne L
  clear a
  generalize (2 : Rat) ^ j = J at *
  generalize (2 : Rat)^k = K at *
  generalize (2 : Rat)^d = D at *
  generalize (2 : Rat)^L = A at *
  grind

theorem shifted_bounds (m : Rat) (d : Nat) (a : 1 ≤ m) (b : m < 2) :
    0 ≤ m * (2^d)⁻¹ ∧ m * (2^d)⁻¹ < 2 ∧ (m * (2^d)⁻¹ < 1 ↔ 0 < d) := by
  cases d with
  | zero => rw [Rat.pow_zero]; grind
  | succ d =>
    have l : (2 : Rat) ≤ 2 ^ (d+1) := by
      rw [← cast_two_pow]
      exact natCast_le_iff.mpr (show 2 ≤ 2 ^ (d+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega)
    have p := Rat.inv_pos.mpr (two_pow_pos (d+1))
    have u := Rat.mul_lt_mul_of_pos_right (show m < 2^(d+1) by grind) p
    rw [Rat.mul_inv_cancel _ (two_pow_ne _)] at u
    have := Rat.mul_nonneg (show 0 ≤ m by grind) (Rat.le_of_lt p)
    grind

/-- Count the shifts above the minimum exponent. -/
def exponentShift (e low : Int) := (e - low).toNat
/-- Shift the significand down for an exponent below the minimum. -/
def adjusted (e low : Int) (m : Rat) := m * ((2 : Rat)^(low-e).toNat)⁻¹
/-- Scale the adjusted significand to put the rounding point at the units digit. -/
def scaledSignificand (e low : Int) (m : Rat) (t : Nat) := adjusted e low m * 2^t

theorem scale_split (X : Rat) (e : Int) (m : Rat) (sc : Scaled X (e,m))
    (f : BinaryFormat) (low : Int) (hl : low = -((f.emax-1 : Nat) : Int)) :
    X = scaledSignificand e low m (f.precision-1) * (2^(exponentShift e low) * f.quantum) := by
  obtain ⟨_,i,j,he,h⟩ := sc
  simp only at he h
  have a := shift_identity m X i j (low-e).toNat (exponentShift e low) (f.emax-1) h
    (by unfold exponentShift; omega)
  unfold scaledSignificand adjusted BinaryFormat.quantum
  rw [a, pow_add']
  have p := two_pow_ne (f.precision-1)
  generalize (2 : Rat)^(f.precision-1) = B at *
  have u := two_pow_ne (f.emax-1)
  generalize (2 : Rat)^(f.emax-1) = A at *
  clear a
  grind

theorem floor_split (w : Rat) (t : Nat) (a : 0 ≤ w) (b : w < 2) :
    ∃ q : Nat, (w*2^t).floor = q ∧ q < 2 * 2^t ∧ (q < 2^t ↔ w < 1) := by
  have p := two_pow_pos t
  have l : 0 ≤ (w*2^t).floor := Rat.le_floor_iff.mpr (Rat.mul_nonneg a (Rat.le_of_lt p))
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le l
  have cmp (n : Nat) : q < n ↔ w * 2^t < (n : Rat) := by
    rw [← Int.ofNat_lt, ← hq, Rat.floor_lt_iff, Rat.intCast_natCast]
  refine ⟨q,hq,?_,?_⟩
  · rw [cmp, Rat.natCast_mul, cast_two_pow]
    exact Rat.mul_lt_mul_of_pos_right b p
  · rw [cmp, cast_two_pow]
    constructor
    · intro h
      apply Rat.not_le.mp
      intro g
      have := Rat.mul_le_mul_of_nonneg_right g (Rat.le_of_lt p)
      rw [Rat.one_mul] at this
      exact Rat.not_le.mpr h this
    · intro h
      have := Rat.mul_lt_mul_of_pos_right h p
      rwa [Rat.one_mul] at this

/-- Measure the fractional part left after taking the floor. -/
def remainderOf (y : Rat) (q : Nat) := y + -(((q : Int) : Rat))
theorem remainderOf_bounds (y : Rat) (q : Nat) (h : y.floor = (q : Int)) :
    0 ≤ remainderOf y q ∧ remainderOf y q < 1 ∧ y = (q : Rat) + remainderOf y q := by
  have a := Rat.floor_le y
  have b := Rat.lt_floor_add_one y
  rw [h] at a b
  rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl] at b
  unfold remainderOf
  rw [← Rat.intCast_natCast]
  grind

/-- The two normalization loops give a significand whose rounding satisfies `Nearest`. -/
theorem normalize (x : Rat) (input : RoundInput x) (f : BinaryFormat) (low : Int)
    (hl : low = -((f.emax-1 : Nat) : Int)) :
    ∃ (e : Int) (m : Rat) (q : Nat),
      input.right 0 = (e,m) ∧
      (scaledSignificand e low m (f.precision-1)).floor = (q : Int) ∧
      (q < f.base ↔ e < low) ∧ q < 2*f.base ∧
      ∀ r : Encoding f, r.neg = decide (x < 0) →
        r.code = min (rounded f (exponentShift e low) q (remainderOf (scaledSignificand e low m (f.precision-1)) q)) f.top →
        Nearest f x r := by
  have nz : x ≠ 0 := input.nonzero
  have p : 0 < absolute x := by unfold absolute; grind
  obtain ⟨sc,a,b⟩ := right_props input _ p rfl
  generalize eq : input.right 0 = v at *
  obtain ⟨e,m⟩ := v
  simp only at a b
  obtain ⟨u,v,d⟩ := shifted_bounds m (low-e).toNat a b
  obtain ⟨q,hq,hi,lo⟩ := floor_split _ (f.precision-1) u v
  have sm : q < f.base ↔ e < low := by unfold BinaryFormat.base; rw [lo,d]; omega
  refine ⟨e,m,q,rfl,hq,sm,hi,?_⟩
  intro r sg c
  obtain ⟨j,k,l⟩ := remainderOf_bounds (scaledSignificand e low m (f.precision-1)) q hq
  apply grid_nearest f x (exponentShift e low) q _ (by unfold exponentShift; omega) hi j k _ r sg c
  rw [← l]
  exact scale_split _ _ _ sc f low hl

theorem model_significand (e low : Int) (m : Rat) (t : Nat) (T : Int) (hT : T = t)
    (d : Decidable ((max (e - low + 1) 0 == 0) = true)) :
    Sail.SailReal.mul (@ite _ ((max (e - low + 1) 0 == 0) = true) d
      (Sail.SailReal.mul m (Sail.SailReal.inv (Sail.SailReal.zpow (Sail.SailReal.ofInt 2) (low - e))))
      m) (Sail.SailReal.zpow (Sail.SailReal.ofInt 2 : Rat) T) = scaledSignificand e low m t := by
  subst T
  rw [zpow_nat]
  unfold scaledSignificand adjusted
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [show low-e = ((low-e).toNat : Int) by omega, zpow_nat]
    rfl
  · rename_i h
    rw [beq_iff_eq] at h
    rw [show (low-e).toNat = 0 by omega, Rat.pow_zero]
    change m * 2^t = _
    grind

end IsaWitness.Release.Export.FpValue
end
