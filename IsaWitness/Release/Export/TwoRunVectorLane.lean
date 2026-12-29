/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Reading and writing one lane of a vector value: small facts that the files about vector instructions share. Facts about Arm alone. -/
public section
namespace IsaWitness.Release.Export.TwoRunVectorLane
open IsaWitness.Forms.Impl.Forms VectorArithmetic
open IsaWitness.Forms.Impl.VectorLanes
open IsaWitness.ModelIface IsaWitness.ModelIface.Core.Export
set_option autoImplicit false

theorem endpoints (i b : Nat) (hb : 0 < b) :
    Sail.Int.toNatChecked (((i : Int) + 1) * b - 1) - Sail.Int.toNatChecked ((i : Int) * b) + 1 = b ∧
    Sail.Int.toNatChecked ((i : Int) * b) = i * b := by
  rw [Int.add_mul, Int.one_mul, ← Int.natCast_mul]
  generalize i * b = m
  have low : Sail.Int.toNatChecked (↑m) = m := by
    rw [sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  have high : Sail.Int.toNatChecked (↑m + (b : Int) - 1) = m + b - 1 := by
    rw [sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  rw [high, low]
  exact ⟨by omega, rfl⟩

theorem elem {w b : Nat} (x : BitVec w) (i : Nat) (hb : 0 < b) :
    element x i b = x.extractLsb' (i * b) b := by
  have ⟨hi, lo⟩ := endpoints i b hb
  unfold element
  rw [SailEq.extractLsb_eq]
  unfold BitVec.extractLsb
  simp only [Int.one_mul, Int.add_mul] at hi
  rw [hi, lo]
  exact sailLibLaws.castWidth_eq _

theorem put {w b : Nat} (x : BitVec w) (i : Nat) (y : BitVec b) (hb : 0 < b) :
    IsaWitness.Forms.Impl.VectorLanes.insert x i b y = Sail.BitVec.updateSubrange' x (i * b) b y := by
  have ⟨hi, lo⟩ := endpoints i b hb
  unfold IsaWitness.Forms.Impl.VectorLanes.insert
  rw [SailEq.updateSubrange_eq, hi, lo, sailLibLaws.castWidth_eq]

theorem putHere {w b : Nat} (x : BitVec w) (i : Nat) (y : BitVec b)
    (hb : 0 < b) (fit : i * b + b ≤ w) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x i b y).extractLsb' (i * b) b = y := by
  rw [put _ _ _ hb]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [SailEq.updateSubrange'_eq, hj,
    show i * b + j < w by omega, show ¬ i * b + j < i * b by omega]

theorem putLater {w b : Nat} (x : BitVec w) (i k : Nat) (y : BitVec b)
    (hb : 0 < b) (lt : i < k) (fit : i * b + b ≤ w) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x k b y).extractLsb' (i * b) b = x.extractLsb' (i * b) b := by
  rw [put _ _ _ hb]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := Nat.mul_le_mul_right b lt
  rw [Nat.succ_mul] at h
  simp [SailEq.updateSubrange'_eq, hj,
    show i * b + j < w by omega, show i * b + j < k * b by omega]

theorem unpack {w b : Nat} (d : Nat → BitVec b) (hb : 0 < b)
    (i n : Nat) (lt : i < n) (fit : i * b + b ≤ w) :
    ((List.range' 0 n).foldl (fun (x : BitVec w) k => IsaWitness.Forms.Impl.VectorLanes.insert x k b (d k)) 0).extractLsb' (i * b) b = d i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range'_1_concat, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · rw [putLater _ _ _ _ hb h fit, ih h]
    · exact putHere _ _ _ hb fit

theorem dims {w : Nat} (g : Shape w) : 0 < g.bits ∧ g.lanes * g.bits = w := by
  cases g with
  | scalar => decide
  | @vector wide l => cases wide <;> cases l <;> decide

theorem extendLane {w b : Nat} (x : BitVec w) (k : Nat) (fit : k + b ≤ w) (le : w ≤ 128) :
    (x.zeroExtend 128).extractLsb' k b = x.extractLsb' k b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show k + j < 128 by omega]

theorem sliceLane {w b : Nat} (x : BitVec 128) (k : Nat) (fit : k + b ≤ w) :
    (x.extractLsb' 0 w).extractLsb' k b = x.extractLsb' k b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj, show k + j < w by omega]

theorem narrow_high {w : Nat} (v : BitVec w) (h : w ≤ 64) :
    (v.zeroExtend 128).extractLsb' 64 64 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have off := BitVec.getLsbD_of_ge v (64 + j) (by omega)
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, off]
  simp

/-- REV can visit the lanes in a different order from the packed permutations. -/
theorem putOther {w b : Nat} (x : BitVec w) (i k : Nat) (y : BitVec b)
    (hb : 0 < b) (ne : i ≠ k) (fit : i * b + b ≤ w) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x k b y).extractLsb' (i * b) b = x.extractLsb' (i * b) b := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact putLater _ _ _ _ hb lt fit
  rw [put _ _ _ hb]
  have h := Nat.mul_le_mul_right b gt
  rw [Nat.succ_mul] at h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hl : ¬ i * b + j < k * b := by omega
  have hu : ¬ i * b + j - k * b < b := by omega
  have off := BitVec.getLsbD_of_ge y _ (Nat.le_of_not_lt hu)
  simp [SailEq.updateSubrange'_eq, hj, show i * b + j < w by omega, hl, hu, off]

end IsaWitness.Release.Export.TwoRunVectorLane
end
