/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Chip.Interface.SveV1.S

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Bytes SimdLength
set_option autoImplicit false

theorem storeCheckedDiv (a b : Nat) :
    Sail.Int.toNatChecked (Int.ediv a b) = a / b := by
  change Sail.Int.toNatChecked ((a : Int) / b) = _
  rw [← Int.natCast_ediv, Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _),
    Int.toNat_natCast]

theorem storeWidth (size : BitVec 2) :
    Sail.Int.toNatChecked (Int.shiftl 8 size.toNat) = 8 * 2 ^ size.toNat :=
  (by decide : ∀ x : BitVec 2,
    Sail.Int.toNatChecked (Int.shiftl 8 x.toNat) = 8 * 2 ^ x.toNat) size

theorem storeMaskBit {n : Nat} (mask : BitVec n) (stride i : Nat)
    (hi : stride * i < n) :
    Mask.active mask ((8 * stride : Nat) : Int) i = mask.getLsbD (stride * i) := by
  have singleton : ∀ b : BitVec 1, Sail.BitVec.join1 [b] = b := by decide
  unfold Mask.active Mask.atBit
  have geom : Int.ediv (Sail.Int.toNatChecked (↑(8 * stride : Nat))) 8 = (stride : Int) := by
    rw [Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]
    change (↑(8 * stride : Nat) : Int) / 8 = _
    omega
  rw [geom]
  dsimp only
  have off : (i : Int) * stride = (↑(stride * i) : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  rw [off]
  simp only [Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _),
    Int.toNat_natCast, Sail.BitVec.access, getElem!_pos mask (stride * i) hi, singleton]
  change (BitVec.ofBool (mask.getLsbD (stride * i)) == 1#1) = _
  cases mask.getLsbD (stride * i) <;> rfl

theorem storeMaskLanes (r : Regs) (pg : Fin 16) (vl stride : Nat) (pos : 0 < stride) :
    ((List.range' 0 (vl / (8 * stride))).filter fun i : Nat =>
      Mask.active (pValue pg (vl / 8) r) (8 * stride : Nat) i) =
    (List.range (vl / (8 * stride))).filter fun i => r._P[pg].getLsbD (stride * i) := by
  rw [← List.range_eq_range']
  apply List.filter_congr
  intro i hi
  have lt : stride * i < vl / 8 := by
    have b := List.mem_range.mp hi
    rw [← Nat.div_div_eq_div_mul] at b
    have le := Nat.mul_le_mul_left stride b
    have := Nat.mul_div_le (vl / 8) stride
    rw [Nat.mul_succ] at le
    omega
  rw [storeMaskBit _ _ _ lt]
  generalize vl / 8 = n at lt ⊢
  cases n with
  | zero => omega
  | succ n =>
    have width : Sail.Int.toNatChecked (↑(n+1 : Nat) - 1) = n := by simp
    unfold pValue
    change (Sail.BitVec.castWidth (m := n+1) (Sail.BitVec.extractLsb r._P[pg]
      (Sail.Int.toNatChecked (↑(n+1 : Nat) - 1)) 0)).getLsbD (stride * i) = _
    rw [width, Sail.BitVec.castWidth_eq]
    change (r._P[pg].extractLsb' 0 (n+1)).getLsbD (stride * i) = _
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add,
      show decide (stride * i < n+1) = true from decide_eq_true lt, Bool.true_and]

theorem storePlanLanes (s : State) (w : BitVec 32) (imm : Bool) :
    let vl := (lengthAt s.regs).toNat
    let width := Sail.Int.toNatChecked (Int.shiftl 8 (w.extractLsb' 21 2).toNat)
    let pg : Fin 16 := ⟨(w.extractLsb' 10 3).toNat,
      Nat.lt_trans (w.extractLsb' 10 3).isLt (of_decide_eq_true rfl)⟩
    let n := Sail.Int.toNatChecked (Int.ediv vl width)
    let p := Sail.Int.toNatChecked (Int.ediv vl 8)
    ((List.range' 0 n).filter fun i : Nat => Mask.active (pValue pg p s.regs) width i) =
      (planOf s w true imm).lanes := by
  intro vl width pg n p
  unfold n p width
  rw [storeWidth, storeCheckedDiv, show Sail.Int.toNatChecked (Int.ediv vl 8) = vl / 8 from
    storeCheckedDiv vl 8, storeMaskLanes _ _ _ _ (Nat.pow_pos (by decide))]
  let stride := 2 ^ (w.extractLsb' 21 2).toNat
  change _ = (List.range (vl / (8 * stride))).filter
    (fun i => ((s.regs._P[pg.val]?).getD 0).getLsbD (stride * i))
  rw [Vector.getElem?_eq_getElem pg.isLt]
  rfl

theorem storePlanBi (s : State) (w : BitVec 32) (i : Nat) :
    let p := planOf s w true true
    St1bBi.address (w.extractLsb' 16 4).toInt (p.vlBits / (8 * p.stride))
      (base (w.extractLsb' 5 5) s.regs) i = p.va i := by
  intro p
  simp only [St1bBi.address, Int.natCast_one, Int.mul_one, Sail.BitVec.addInt, BitVec.ofInt_add,
    BitVec.ofInt_natCast, ← BitVec.add_assoc]
  rfl

theorem storePlanBr (s : State) (w : BitVec 32) (i : Nat)
    (valid : (w.extractLsb' 16 5).toNat ≠ 31) :
    St1bBr.address (base (w.extractLsb' 5 5) s.regs, St1bBr.offset (w.extractLsb' 16 5) s.regs) i =
      (planOf s w true false).va i := by
  simp only [St1bBr.address, St1bBr.offset, ite_eq_right_of_eq_false _ _ (eq_false
      valid), Int.natCast_one, Int.mul_one, Sail.BitVec.addInt,
    BitVec.ofInt_add, BitVec.ofInt_natCast, ← BitVec.add_assoc]
  rw [BitVec.ofNat_toNat]
  rfl

end IsaWitness.Std.SveV1
