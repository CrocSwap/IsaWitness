/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.Leak.FlatLE
set_option autoImplicit false

public section

/-- The little-endian value of `n` bytes of `f` from `va`. -/
@[expose] def leVal (f : Nat → BitVec 8) (va n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (f (va + i)).toNat + 256 * acc) 0

theorem leVal_succ (f : Nat → BitVec 8) (va n : Nat) :
    leVal f va (n + 1) = (f va).toNat + 256 * leVal f (va + 1) n := by
  unfold leVal
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
  congr 2
  apply congrArg (fun g => List.foldr g 0 (List.range n))
  funext i acc
  rw [show va + (i + 1) = va + 1 + i by omega]

theorem leVal_digits (f : Nat → BitVec 8) :
    ∀ (n va x : Nat), (∀ i < n, (f (va + i)).toNat = x / 256 ^ i % 256) → leVal f va n = x % 256 ^ n
  | 0, _, x, _ => by simp [leVal, Nat.mod_one]
  | n + 1, va, x, h => by
    rw [leVal_succ, leVal_digits f n (va + 1) (x / 256) (fun i hi => by
      rw [show va + 1 + i = va + (i + 1) by omega, h (i + 1) (by omega), Nat.pow_succ,
          Nat.mul_comm (256 ^ i) 256,
        ← Nat.div_div_eq_div_mul])]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [h0, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

/-- A bit vector whose byte `i` is `f (va + i)` has the little-endian value of those bytes. -/
theorem toNat_eq_leVal {n : Nat} (v : BitVec (n * 8)) (f : Nat → BitVec 8) (va : Nat)
    (h : ∀ i < n, v.extractLsb' (8 * i) 8 = f (va + i)) : v.toNat = leVal f va n := by
  rw [leVal_digits f n va v.toNat (fun i hi => by
    rw [← h i hi, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]])]
  have hlt := v.isLt
  exact (Nat.mod_eq_of_lt (by rw [show (256 : Nat) ^ n = 2 ^ (n * 8) by
      rw [Nat.mul_comm, Nat.pow_mul]]; exact hlt)).symm

end

end IsaWitness.Std.Leak.FlatLE
