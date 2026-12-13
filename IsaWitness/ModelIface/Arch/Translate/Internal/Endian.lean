module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Bytes

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem castWidth_toNat {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth x : BitVec m).toNat = x.toNat := by
  subst h; simp

theorem sextract_toNat {w : Nat} (x : BitVec w) (hi lo : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat = x.toNat / 2 ^ lo % 2 ^ (hi - lo + 1) := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, Nat.shiftRight_eq_div_pow]

theorem reverse64_toNat (x : BitVec 64) :
    (reverse_endianness x).toNat =
      (x.toNat % 256) * 2 ^ 56 + (x.toNat / 2 ^ 8 % 256) * 2 ^ 48 + (x.toNat / 2 ^ 16 % 256) * 2 ^
          40 +
      (x.toNat / 2 ^ 24 % 256) * 2 ^ 32 + (x.toNat / 2 ^ 32 % 256) * 2 ^ 24 + (x.toNat / 2 ^ 40 %
          256) * 2 ^ 16 +
      (x.toNat / 2 ^ 48 % 256) * 2 ^ 8 + x.toNat / 2 ^ 56 % 256 := by
  unfold reverse_endianness
  simp only [Sail.BitVec.length, Nat.reduceBEq, Bool.false_eq_true, ite_false, ite_true,
      BitVec.length]
  rw [castWidth_toNat _ rfl]
  rw [BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append,
      BitVec.toNat_append,
    BitVec.toNat_append, BitVec.toNat_append]
  simp only [sextract_toNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.pow_zero, Nat.div_one]
  simp (disch := (simp only [Nat.reducePow]; omega)) only [shift_or_eq_add]
  simp only [Nat.reducePow]
  omega

theorem or_disj {x y K : Nat} (hx : x % 2 ^ K = 0) (hy : y < 2 ^ K) : x ||| y = x + y := by
  have e : x = 2 ^ K * (x / 2 ^ K) := by
    have := Nat.div_add_mod x (2 ^ K); omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hy]

theorem or_shl8 {x b k : Nat} (hx : x % 2 ^ (k + 8) = 0) (hb : b < 2 ^ 8) : x ||| b <<< k = x + b *
    2 ^ k := by
  rw [or_disj hx, Nat.shiftLeft_eq]
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  rw [Nat.mul_comm (2 ^ k)]
  exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k)

/-- The model's byte reversal turns the spec's little-endian descriptor read into its big-endian
  one. -/
theorem reverse_readDesc (m : PhysMem) (a : Nat) : reverse_endianness (readDesc m false a) =
    readDesc m true a := by
  apply BitVec.eq_of_toNat_eq
  rw [reverse64_toNat]
  have l0 := (m a).isLt; have l1 := (m (a + 1)).isLt; have l2 := (m (a + 2)).isLt; have l3 := (m (a
      + 3)).isLt
  have l4 := (m (a + 4)).isLt; have l5 := (m (a + 5)).isLt; have l6 := (m (a + 6)).isLt
  have l7 := (m (a + 7)).isLt
  simp only [readDesc, Nat.add_zero, List.range, List.range.loop, List.foldl, Bool.false_eq_true,
      ite_false,
    ite_true, BitVec.toNat_ofNat, Nat.zero_or, Nat.mul_zero, Nat.mul_one, Nat.reduceMul,
    Nat.reduceSub, Nat.reducePow] at *
  simp (disch := (simp only [Nat.reducePow, Nat.reduceAdd, Nat.shiftLeft_eq]; omega)) only
      [or_shift_eq_add,
    or_shl8]
  simp only [Nat.reducePow, Nat.shiftLeft_eq, Nat.mul_one]
  generalize (m a).toNat = b0 at *
  generalize (m (a + 1)).toNat = b1 at *
  generalize (m (a + 2)).toNat = b2 at *
  generalize (m (a + 3)).toNat = b3 at *
  generalize (m (a + 4)).toNat = b4 at *
  generalize (m (a + 5)).toNat = b5 at *
  generalize (m (a + 6)).toNat = b6 at *
  generalize (m (a + 7)).toNat = b7 at *
  rw [Nat.mod_eq_of_lt (by omega : b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 +
      b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936 < 18446744073709551616)]
  rw [Nat.mod_eq_of_lt (by
      omega : b0 * 72057594037927936 + b1 * 281474976710656 + b2 * 1099511627776 +
      b3 * 4294967296 + b4 * 16777216 + b5 * 65536 + b6 * 256 + b7 < 18446744073709551616)]
  have e0 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) % 256 = b0 := by omega
  have e1 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 256 % 256 = b1 := by omega
  have e2 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 65536 % 256 = b2 := by omega
  have e3 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 16777216 % 256 = b3 := by omega
  have e4 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 4294967296 % 256 = b4 := by omega
  have e5 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 1099511627776 % 256 = b5 := by omega
  have e6 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 281474976710656 % 256 = b6 := by omega
  have e7 : (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6
      * 281474976710656 + b7 * 72057594037927936) / 72057594037927936 % 256 = b7 := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
end IsaWitness.Std.Translate.Proof
