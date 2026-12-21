/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
set_option autoImplicit false

theorem alignBits16_toNat (x : BitVec 64) : (Align_bits x 16).toNat = x.toNat / 16 * 16 := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hlt := x.isLt
  split
  · rename_i hc
    exfalso
    have : ¬ ((x.toNat : Int) < 0) := by omega
    simp_all
  · have hm : ((x.toNat : Int) / 16 * 16 % 2 ^ (BitVec.length x + 1)) = (x.toNat : Int) / 16 * 16 :=
      Int.emod_eq_of_lt (by omega) (by show (x.toNat : Int) / 16 * 16 < 2 ^ (64 + 1); omega)
    rw [hm]
    omega

theorem inQuantity16_toNat {va : BitVec 64} {n : Nat} (h : inQuantity16 va n) (hn : 1 ≤ n)
    (hn16 : n ≤ 16) : va.toNat % 16 + n ≤ 16 := by
  unfold inQuantity16 at h
  have h' := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [alignBits16_toNat, alignBits16_toNat] at h'
  have hA : (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat =
      (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 := by
    unfold Sail.BitVec.subInt Sail.BitVec.addInt
    simp [BitVec.toNat_add, BitVec.toNat_sub]
    omega
  rw [hA] at h'
  have := va.isLt
  omega

theorem subInt_addInt_toNat (va : BitVec 64) (n : Nat) :
    (BitVec.subInt (BitVec.addInt va (n : Int)) 1).toNat =
      (va.toNat + n + (2 ^ 64 - 1)) % 2 ^ 64 := by
  unfold Sail.BitVec.subInt Sail.BitVec.addInt
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem inQuantity16_of {va : BitVec 64} {n : Nat} (h : va.toNat % 16 + n ≤ 16) (hn : 1 ≤ n) :
    inQuantity16 va n := by
  unfold inQuantity16
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [alignBits16_toNat, alignBits16_toNat, subInt_addInt_toNat]
  have := va.isLt
  omega

/-- An `n`-aligned access of at most 16 bytes lies in one 16-byte quantity. -/
theorem inQuantity16_of_aligned {va : BitVec 64} {n : Nat}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hal : isAligned va n = true) : inQuantity16 va n := by
  have h : va.toNat % n = 0 := by unfold isAligned at hal; simpa using hal
  apply inQuantity16_of _ (by omega)
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> omega

end IsaWitness.Std.Mem.Store
