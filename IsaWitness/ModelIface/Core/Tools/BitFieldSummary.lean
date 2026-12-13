/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
-- CORE: generic bitvector update/extraction mathematics; no machine configuration or model program.
public import Sail
public import Init.Omega

@[expose] public section
noncomputable section
namespace IsaWitness.Std.Kit.BitFieldSummary
theorem getLsbD_update_below (x : BitVec w) (y : BitVec len) (start i : Nat)
    (h : i < start) :
    (Sail.BitVec.updateSubrange' x start len y).getLsbD i = x.getLsbD i := by
  by_cases hw : i < w
  · simp [Sail.BitVec.updateSubrange', BitVec.getLsbD_shiftLeft, h, hw,
      Nat.not_le_of_lt h]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hw),
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hw)]
@[simp] theorem extract_update_below (x : BitVec w) (hi lo uhi ulo : Nat)
    (y : BitVec (uhi - ulo + 1)) (hlo : lo ≤ hi) (h : hi < ulo) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange x uhi ulo y) hi lo =
      Sail.BitVec.extractLsb x hi lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases hi' : i < hi - lo + 1
  · have hpos : lo + i < ulo := by omega
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb',
      hi', Sail.BitVec.updateSubrange, getLsbD_update_below, hpos]
  · simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', hi']
end IsaWitness.Std.Kit.BitFieldSummary

namespace IsaWitness.Std.Kit.BitFieldSummary
-- CORE: generic bitwise mathematics. Widths, indices, masks and permutations are arbitrary;
-- generated interfaces supply any connection to a machine operation.

theorem getLsbD_update_above (x : BitVec w) (y : BitVec len) (start i : Nat)
    (h : start + len ≤ i) :
    (Sail.BitVec.updateSubrange' x start len y).getLsbD i = x.getLsbD i := by
  by_cases hw : i < w
  · have hs : start ≤ i := by omega
    have hl : len ≤ i - start := by omega
    simp [Sail.BitVec.updateSubrange', BitVec.getLsbD_shiftLeft, hw, hs,
      BitVec.getLsbD_of_ge _ _ hl]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hw),
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hw)]

theorem getLsbD_update_other (x : BitVec w) (value : BitVec 1) (atBit i : Nat)
    (h : i ≠ atBit) :
    (Sail.BitVec.update x atBit value).getLsbD i = x.getLsbD i := by
  by_cases hi : i < atBit
  · exact getLsbD_update_below x value atBit i hi
  · exact getLsbD_update_above x value atBit i (by omega)

theorem masked_update (x mask : BitVec w) (value : BitVec 1) (atBit : Nat)
    (hmask : mask.getLsbD atBit = true) :
    (Sail.BitVec.update x atBit value) &&& ~~~mask = x &&& ~~~mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = atBit
  · subst i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hmask, Bool.not_true, Bool.and_false]
  · simp only [BitVec.getLsbD_and, getLsbD_update_other x value atBit i h]

theorem bit_permutation_involutive (f : BitVec w → BitVec w) (perm : Fin w → Fin w)
    (hbits : ∀ (x : BitVec w) (i : Fin w), (f x).getLsbD i.val = x.getLsbD (perm i).val)
    (hinv : ∀ i, perm (perm i) = i) (x : BitVec w) : f (f x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [hbits (f x) ⟨i,hi⟩, hbits x (perm ⟨i,hi⟩), hinv]

end IsaWitness.Std.Kit.BitFieldSummary

