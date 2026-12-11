/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.Sha1Math

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto.Sm3

def mix (word : BitVec 32) : BitVec 32 :=
  word ^^^ rotateLeft word 15 ^^^ rotateLeft word 23

@[simp] theorem full128 (x : BitVec 128) : Sail.BitVec.extractLsb x 127 0 = x :=
  BitVec.extractLsb'_eq_self

@[simp] theorem overwrite128 (old x : BitVec 128) : Sail.BitVec.updateSubrange old 127 0 x = x := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

theorem upperWord (x : BitVec 128) (w : BitVec 32) :
    Sail.BitVec.updateSubrange x 127 96 w = w +++ Sail.BitVec.extractLsb x 95 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append w (Sail.BitVec.extractLsb x 95 0)).getLsbD i =
      if i < 96 then (Sail.BitVec.extractLsb x 95 0).getLsbD i
      else w.getLsbD (i - 96) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' x 96 32 w).getLsbD i =
    (BitVec.append w (Sail.BitVec.extractLsb x 95 0)).getLsbD i
  simp only [Sha1.getWordInsert _ _ _ _ bound, appendLsb]
  by_cases hlo : i < 96
  · simp only [ite_eq_left hlo, ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
    change _ = (BitVec.extractLsb' 0 96 x).getLsbD i
    simp [BitVec.getLsbD_extractLsb', hlo]
  · simp only [ite_eq_right hlo, ite_eq_left (show 96 ≤ i ∧ i < 96 + 32 by omega)]

theorem lowerWords (x : BitVec 128) (w : BitVec 96) :
    Sail.BitVec.updateSubrange x 95 0 w = Sail.BitVec.extractLsb x 127 96 +++ w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append (Sail.BitVec.extractLsb x 127 96) w).getLsbD i =
      if i < 96 then w.getLsbD i
      else (Sail.BitVec.extractLsb x 127 96).getLsbD (i - 96) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' x 0 96 w).getLsbD i =
    (BitVec.append (Sail.BitVec.extractLsb x 127 96) w).getLsbD i
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, bound, appendLsb, Nat.not_lt_zero, Bool.false_or, Bool.true_and,
    Nat.sub_zero]
  by_cases hlo : i < 96
  · simp [hlo]
  · have noWord : w.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [hlo]
    have index : 96 + (i - 96) = i := by omega
    have high : i - 96 < 32 := by omega
    change _ = if i < 96 then _ else (BitVec.extractLsb' 96 32 x).getLsbD (i - 96)
    simp [hlo, noWord, BitVec.getLsbD_extractLsb', index, high, Nat.add_comm]

theorem lowerExtract (high : BitVec 32) (low : BitVec 96) :
    Sail.BitVec.extractLsb (high +++ low) 95 0 = low :=
  BitVec.extractLsb'_append_eq_right

theorem upperExtract (high : BitVec 32) (low : BitVec 96) :
    Sail.BitVec.extractLsb (high +++ low) 127 96 = high :=
  BitVec.extractLsb'_append_eq_left

theorem setWord_last (v : BitVec 128) (lane : Nat) (a b : BitVec 32) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v (lane * 32) 32 a)
      (lane * 32) 32 b = Sail.BitVec.updateSubrange' v (lane * 32) 32 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sha1.getWordInsert _ _ _ _ hi]
  split <;> simp_all

def wordAt {w : Nat} (v : BitVec w) (lane : Nat) : BitVec 32 := v.extractLsb' (lane * 32) 32

def setWord (v : BitVec 128) (lane : Nat) (word : BitVec 32) : BitVec 128 :=
  Sail.BitVec.updateSubrange' v (lane * 32) 32 word

theorem wordAt_set (v : BitVec 128) (read write : Nat) (x : BitVec 32) (bound : read < 4) :
    wordAt (setWord v write x) read = if read = write then x else wordAt v read := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : read * 32 + i < 128 := by omega
  simp only [wordAt, setWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Sha1.getWordInsert _ _ _ _ hb]
  by_cases eq : read = write
  · subst write
    have inRange : read * 32 ≤ read * 32 + i ∧ read * 32 + i < read * 32 + 32 := by omega
    simp only [ite_eq_left inRange, Nat.add_sub_cancel_left, ↓reduceIte]
  · have outside : ¬ (write * 32 ≤ read * 32 + i ∧ read * 32 + i < write * 32 + 32) := by omega
    simp only [ite_eq_right outside, ite_eq_right eq, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]

theorem wordAt_lower {high : BitVec 32} {low : BitVec 96} (i : Nat) (bound : i < 3) :
    wordAt (high +++ low) i = wordAt low i :=
  BitVec.extractLsb'_append_eq_of_add_le (by omega)

theorem setWords (v : BitVec 128) (a b c d : BitVec 32) :
    setWord (setWord (setWord (setWord v 0 a) 1 b) 2 c) 3 d = d +++ c +++ b +++ a :=
  Sha1.replaceWords v a b c d

end IsaWitness.Std.Forms.Crypto.Sm3
