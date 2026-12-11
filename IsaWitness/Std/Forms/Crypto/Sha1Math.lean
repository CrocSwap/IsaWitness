/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangeFold
public import IsaWitness.Std.Kit.VectorLanes

@[expose] public section

-- CORE: A SHA-1 round updates one scalar and the packed four-word accumulator.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto.Sha1

abbrev WordFn := BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
abbrev HashState := BitVec 128 × BitVec 32

def hashRound (f : WordFn) (w : BitVec 128) (e : Nat) (acc : HashState) : BitVec 32 × HashState :=
  let x := acc.1
  let y := acc.2
  let t := f (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64)
    (Sail.BitVec.extractLsb x 127 96)
  let a := rotateLeft (Sail.BitVec.extractLsb x 31 0) 5
  let y := y + a + t + element w e 32
  let b := rotateLeft (Sail.BitVec.extractLsb x 63 32) 30
  let x := Sail.BitVec.updateSubrange x 63 32 b
  let mix := rotateLeft (y +++ x) 32
  (t, Sail.BitVec.extractLsb mix 127 0, Sail.BitVec.extractLsb mix 159 128)

def hashRounds (f : WordFn) (x : BitVec 128) (y : BitVec 32) (w : BitVec 128) : BitVec 128 :=
  ((List.range' 0 4).foldl (fun acc e => (hashRound f w e acc).2) (x, y)).1

theorem hashLoop_value (f : WordFn) (w : BitVec 128) (xs : List Nat) (t : BitVec 32)
    (acc : HashState) :
    ((xs.foldl (fun (a : BitVec 32 × HashState) e => hashRound f w e a.2) (t, acc)).2) =
      xs.foldl (fun a e => (hashRound f w e a).2) acc := by
  induction xs generalizing t acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    obtain ⟨t', acc'⟩ := hashRound f w e acc
    exact ih t' acc'

def schedule0 (d n m : BitVec 128) : BitVec 128 :=
  ((Sail.BitVec.extractLsb n 63 0) +++ (Sail.BitVec.extractLsb d 127 64)) ^^^ d ^^^ m

def schedule1 (d n : BitVec 128) : BitVec 128 :=
  let t := d ^^^ (n >>> 32)
  let w0 := rotateLeft (Sail.BitVec.extractLsb t 31 0) 1
  let w1 := rotateLeft (Sail.BitVec.extractLsb t 63 32) 1
  let w2 := rotateLeft (Sail.BitVec.extractLsb t 95 64) 1
  let w3 := rotateLeft (Sail.BitVec.extractLsb t 127 96) 1
  let w4 := rotateLeft (Sail.BitVec.extractLsb t 31 0) 2
  ((w3 ^^^ w4) +++ w2) +++ w1 +++ w0

theorem getWordInsert (old : BitVec 128) (word : BitVec 32) (lo i : Nat) (hi : i < 128) :
    (Sail.BitVec.updateSubrange' old lo 32 word).getLsbD i =
      if lo ≤ i ∧ i < lo + 32 then word.getLsbD (i - lo) else old.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  by_cases h0 : i < lo
  · have hn : ¬ lo ≤ i := by omega
    simp [h0, hn]
  by_cases h1 : i < lo + 32
  · have h2 : lo ≤ i := by omega
    have h3 : i - lo < 32 := by omega
    have h4 : i - lo < 128 := by omega
    simp [h0, h1, h2, h3, h4]
  · have h2 : ¬ i - lo < 32 := by omega
    have hb : word.getLsbD (i - lo) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h2]
    simp [h0, h1, h2, hb]

theorem replaceWords (seed : BitVec 128) (w0 w1 w2 w3 : BitVec 32) :
    Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange seed 31 0 w0) 63 32 w1) 95 64 w2)
      127 96 w3 = ((w3 +++ w2) +++ w1) +++ w0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Nat.reduceAdd, Nat.reduceSub, getWordInsert _ _ _ _ hi]
  have appendLsb {n m : Nat} (a : BitVec n) (b : BitVec m) (j : Nat) :
      (BitVec.append a b).getLsbD j = if j < m then b.getLsbD j else a.getLsbD (j - m) :=
    BitVec.getLsbD_append
  change _ = BitVec.getLsbD (BitVec.append (BitVec.append (BitVec.append w3 w2) w1) w0) i
  simp only [appendLsb]
  by_cases h0 : i < 32
  · simp only [ite_eq_left h0, ite_eq_left (show 0 ≤ i ∧ i < 0 + 32 by omega), ite_eq_right (show ¬ (32 ≤ i ∧ i < 32 + 32) by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 32) by omega), ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega), Nat.sub_zero]
  by_cases h1 : i < 64
  · simp only [ite_eq_right h0, ite_eq_left (show i - 32 < 32 by omega), ite_eq_left (show 32 ≤ i ∧ i < 32 + 32 by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 32) by omega), ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
  by_cases h2 : i < 96
  · simp only [ite_eq_right h0, ite_eq_right (show ¬ i - 32 < 32 by omega), ite_eq_left (show i - 32 - 32 < 32 by omega),
      ite_eq_left (show 64 ≤ i ∧ i < 64 + 32 by omega), ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
    rw [show i - 32 - 32 = i - 64 by omega]
  · simp only [ite_eq_right h0, ite_eq_right (show ¬ i - 32 < 32 by omega), ite_eq_right (show ¬ i - 32 - 32 < 32 by omega),
      ite_eq_left (show 96 ≤ i ∧ i < 96 + 32 by omega)]
    rw [show i - 32 - 32 - 32 = i - 96 by omega]

end IsaWitness.Std.Forms.Crypto.Sha1
