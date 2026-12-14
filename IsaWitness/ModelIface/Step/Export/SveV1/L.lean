/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.FaultPost
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Lane
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Idle
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Write
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Zero
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Cut
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Control
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Error
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.UpperWitness
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Abort
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Call
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Single
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Read
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Chip.Interface.SveV1.LV2

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

theorem loadMaskBit {n : Nat} (mask : BitVec n) {i : Nat} (hi : i < n) :
    Mask.active mask 8 i = mask.getLsbD i := by
  have singleton : ∀ b : BitVec 1, Sail.BitVec.join1 [b] = b := by decide
  unfold Mask.active Mask.atBit
  rw [show (Int.ediv (Sail.Int.toNatChecked 8) 8) = 1 by rfl]
  simp only [Int.mul_one, Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg i),
    Int.toNat_natCast, Sail.BitVec.access, getElem!_pos mask i hi, singleton]
  change (BitVec.ofBool (mask.getLsbD i) == 1#1) = _
  cases mask.getLsbD i <;> rfl

open Bytes

theorem loadMaskLanes (r : Regs) (pg : Fin 16) (n : Nat) :
    ((List.range' 0 n).filter fun i : Nat => Mask.active (pValue pg n r) 8 i) =
      (List.range n).filter (r._P[pg].getLsbD) := by
  rw [← List.range_eq_range']
  apply List.filter_congr
  intro i hi
  have lt := List.mem_range.mp hi
  rw [loadMaskBit _ lt]
  cases n with
  | zero => omega
  | succ n =>
    have width : Sail.Int.toNatChecked (↑(n+1 : Nat) - 1) = n := by simp
    unfold pValue
    change (Sail.BitVec.castWidth (m := n+1) (Sail.BitVec.extractLsb r._P[pg]
      (Sail.Int.toNatChecked (↑(n+1 : Nat) - 1)) 0)).getLsbD i = _
    rw [width, Sail.BitVec.castWidth_eq]
    change (r._P[pg].extractLsb' 0 (n+1)).getLsbD i = _
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add,
      show decide (i < n+1) = true from decide_eq_true lt, Bool.true_and]

theorem loadBiVA (b : BitVec 64) (imm : BitVec 4) (n i : Nat) :
    Ld1bBi.address imm.toInt n b i =
      b + BitVec.ofInt 64 (imm.toInt * n) + BitVec.ofNat 64 i := by
  simp [Ld1bBi.address, Sail.BitVec.addInt, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.add_assoc]

theorem loadBrVA (b off : BitVec 64) (i : Nat) :
    Ld1bBr.address (b,off) i = b + off + BitVec.ofNat 64 i := by
  simp [Ld1bBr.address, Sail.BitVec.addInt, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.add_assoc]

open SimdLength

theorem loadPlanLanes (s : State) (w : BitVec 32) (imm : Bool) :
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
    let pg : Fin 16 := ⟨(w.extractLsb' 10 3).toNat,
      Nat.lt_trans (w.extractLsb' 10 3).isLt (of_decide_eq_true rfl)⟩
    ((List.range' 0 n).filter fun i : Nat => Mask.active (pValue pg n s.regs) 8 i) =
      (planOf s w false imm).lanes := by
  intro n pg
  have hn : n = (lengthAt s.regs).toNat / 8 := by
    change Sail.Int.toNatChecked (↑(lengthAt s.regs).toNat / ↑(8 : Nat)) = _
    rw [← Int.natCast_ediv, Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _),
      Int.toNat_natCast]
  rw [loadMaskLanes, hn]
  change _ = (List.range ((lengthAt s.regs).toNat / 8)).filter
    (fun i => ((s.regs._P[pg.val]?).getD 0).getLsbD (1 * i))
  simp only [Vector.getElem?_eq_getElem pg.isLt, Option.getD_some, Nat.one_mul]
  rfl

theorem loadPlanBi (s : State) (w : BitVec 32) (i : Nat) :
    Ld1bBi.address (w.extractLsb' 16 4).toInt ((lengthAt s.regs).toNat / 8)
      (base (w.extractLsb' 5 5) s.regs) i = (planOf s w false true).va i := by
  rw [loadBiVA]
  rfl

theorem loadPlanBr (s : State) (w : BitVec 32) (i : Nat)
    (valid : (w.extractLsb' 16 5).toNat ≠ 31) :
    Ld1bBr.address (base (w.extractLsb' 5 5) s.regs,
      Ld1bBr.offset (w.extractLsb' 16 5) s.regs) i = (planOf s w false false).va i := by
  rw [loadBrVA, Ld1bBr.offset, ite_eq_right_of_eq_false _ _ (eq_false valid)]
  rfl

end IsaWitness.Std.SveV1
