module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Assemble

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! # L2: the model's VA range check is the spec's `vaOutOfRange` -/

theorem and_mask (x j l : Nat) : x &&& ((2 ^ l - 1) <<< j) = ((x >>> j) % 2 ^ l) <<< j := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases h : j ≤ i
  · have : j + (i - j) = i := by omega
    simp [h, this, Bool.and_comm]
  · simp [h]

theorem shl_eq_zero (y j : Nat) : (y <<< j == 0) = (y == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Nat.shiftLeft_eq]
  constructor
  · intro h; rcases Nat.mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos _))
  · intro h; simp [h]

theorem shl_inj (y z j : Nat) : (y <<< j == z <<< j) = (y == z) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  constructor
  · intro h; exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h
  · intro h; rw [h]

/-- The model's subrange mask at the VA range check's positions, as a number. -/
theorem slice_mask_val (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t < 64) (hle : 64 -
    t ≤ top) :
    (slice_mask (n := 64) ((64 : Int) - (t : Int)) ((top : Int) - ((64 : Int) - (t : Int)) + 1)) =
      BitVec.ofNat 64 ((2 ^ (top + 1 - (64 - t)) - 1) <<< (64 - t)) := by
  rcases htop with rfl | rfl <;>
  · revert t; decide

/-- A field shifted back into place stays below `2 ^ 64` when it ends at bit 63 or below. -/
theorem field_shl_lt (x top j : Nat) (hj : j ≤ top) (htop : top ≤ 63) :
    ((x >>> j) % 2 ^ (top + 1 - j)) <<< j < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have h1 : (x >>> j) % 2 ^ (top + 1 - j) < 2 ^ (top + 1 - j) := Nat.mod_lt _ (Nat.pow_pos (by
      decide))
  have h2 : 2 ^ (top + 1 - j) * 2 ^ j ≤ 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc (x >>> j) % 2 ^ (top + 1 - j) * 2 ^ j < 2 ^ (top + 1 - j) * 2 ^ j :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    _ ≤ 2 ^ 64 := h2

theorem extzv_zero : (extzv (m := 64) (0#1 : BitVec 1)) = 0#64 := by decide

theorem mask_toNat (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t < 64) (hle : 64 - t ≤
    top) :
    (slice_mask (n := 64) ((64 : Int) - (t : Int)) ((top : Int) - ((64 : Int) - (t : Int)) +
        1)).toNat =
      (2 ^ (top + 1 - (64 - t)) - 1) <<< (64 - t) := by
  rw [slice_mask_val top htop t ht hle, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := field_shl_lt ((2 ^ (top + 1 - (64 - t)) - 1) <<< (64 - t)) top (64 - t) hle (by omega)
  rwa [Nat.shiftLeft_shiftRight, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))]
      at this

theorem va_and_mask (va : BitVec 64) (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t <
    64)
    (hle : 64 - t ≤ top) :
    (va &&& slice_mask (n := 64) ((64 : Int) - (t : Int)) ((top : Int) - ((64 : Int) - (t : Int)) +
        1)).toNat =
      field va.toNat top (64 - t) <<< (64 - t) := by
  rw [BitVec.toNat_and, mask_toNat top htop t ht hle, and_mask]; rfl

theorem is_zero_va (va : BitVec 64) (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t < 64)
    (hle : 64 - t ≤ top) :
    is_zero_subrange va (top : Int) ((64 : Int) - (t : Int)) = (field va.toNat top (64 - t) == 0) :=
        by
  unfold is_zero_subrange
  simp only [Sail.BitVec.length, Sail.BitVec.castWidth, dite_true, extzv_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.toNat_eq, va_and_mask va top htop t ht hle,
      BitVec.toNat_ofNat,
    Nat.zero_mod, ← beq_iff_eq, shl_eq_zero, beq_iff_eq]

theorem is_ones_va (va : BitVec 64) (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t < 64)
    (hle : 64 - t ≤ top) :
    is_ones_subrange va (top : Int) ((64 : Int) - (t : Int)) =
      (field va.toNat top (64 - t) == 2 ^ (top + 1 - (64 - t)) - 1) := by
  unfold is_ones_subrange
  simp only [Sail.BitVec.length, Sail.BitVec.castWidth, dite_true]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.toNat_eq, va_and_mask va top htop t ht hle,
    mask_toNat top htop t ht hle, ← beq_iff_eq, shl_inj, beq_iff_eq]

theorem getVARange_eq (va : BitVec 64) :
    (AArch64_GetVARange va == VARange.VARange_LOWER) = !upperHalf va := by
  unfold AArch64_GetVARange upperHalf
  rw [access55]
  cases va.getLsbD 55 <;> decide

theorem vaOOR_top (va : BitVec 64) (top : Nat) (htop : top = 55 ∨ top = 63) (t : Nat) (ht : t < 64)
    :
    (if ((top : Int) <b ((64 : Int) -i (t : Int))) = true then false
      else if (AArch64_GetVARange va == VARange.VARange_LOWER) = true
        then !is_zero_subrange va (top : Int) ((64 : Int) -i (t : Int))
        else !is_ones_subrange va (top : Int) ((64 : Int) -i (t : Int))) =
    (if top < 64 - t then false
      else if upperHalf va then field va.toNat top (64 - t) != 2 ^ (top + 1 - (64 - t)) - 1
      else field va.toNat top (64 - t) != 0) := by
  have hc : (((top : Int) <b ((64 : Int) -i (t : Int))) = true) ↔ top < 64 - t := by
    simp only [decide_eq_true_eq]; omega
  by_cases h : top < 64 - t
  · simp [hc.mpr h, h]
  · have h' : ¬ (((top : Int) <b ((64 : Int) -i (t : Int))) = true) := fun e => h (hc.mp e)
    simp only [h', h, ite_false, getVARange_eq]
    have hle : 64 - t ≤ top := by omega
    rw [is_zero_va va top htop t ht hle, is_ones_va va top htop t ht hle]
    cases upperHalf va <;> simp [bne]

theorem vaOOR_eq (c : Cfg) (w : S1TTWParams) (regime : Regime) (hU : HasUnprivileged regime = true)
    (hmtx : w.mtx = 0#1) (htbi : c.tbi = (w.tbi == 1#1)) (htbid : c.tbid = (w.tbid == 1#1))
    (htx : c.txsz = w.txsz.toNat) (acc : AccessDescriptor) (aligned : Bool) (va : BitVec 64) :
    AArch64_VAIsOutOfRange va acc.acctype regime w = c.vaOutOfRange (accessOf acc aligned) va := by
  have ht : w.txsz.toNat < 64 := w.txsz.isLt
  unfold AArch64_VAIsOutOfRange Cfg.vaOutOfRange Cfg.addrTop Cfg.iaBits
  simp only [hmtx, hU, AArch64_AddrTop, AArch64_IASize, accessOf, htbi, htbid, htx, ite_true]
  have hv := vaOOR_top va
  simp only [show ((0#1 == 1#1) = true) = False from by decide, ite_false] at *
  by_cases h1 : (w.tbid == 1#1 && acc.acctype == AccessType.AccessType_IFETCH) = true
  · simp only [h1, ite_true]; exact_mod_cast hv 63 (.inr rfl) _ ht
  · by_cases h2 : (w.tbi == 1#1) = true
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true]; exact_mod_cast hv 55 (.inl rfl) _
        ht
    · simp only [h1, h2, ite_false, Bool.false_eq_true]; exact_mod_cast hv 63 (.inr rfl) _ ht

end IsaWitness.Std.Translate.Proof
