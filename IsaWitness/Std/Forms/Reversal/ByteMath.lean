/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Reversal.Bit

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Reversal.Byte

inductive Shape
  | W16 | W32 | X16 | X32 | X64

abbrev Shape.width : Shape → Nat
  | .W16 | .W32 => 32
  | .X16 | .X32 | .X64 => 64

def Shape.bytes : Shape → Nat
  | .W16 | .X16 => 2
  | .W32 | .X32 => 4
  | .X64 => 8

def lanes (shape : Shape) : List (Nat × Nat) :=
  (List.range (shape.width / 8)).map fun i =>
    (8 * i, 8 * (i / shape.bytes * shape.bytes + (shape.bytes - 1 - i % shape.bytes)))

def writeLane {w : Nat} (src : BitVec w) (lane : Nat × Nat) (dst : BitVec w) : BitVec w :=
  Sail.BitVec.updateSubrange' dst lane.2 8 (src.extractLsb' lane.1 8)

def foldSwap (shape : Shape) (src init : BitVec shape.width) : BitVec shape.width :=
  (lanes shape).foldl (fun dst lane => writeLane src lane dst) init

def swap (shape : Shape) (src : BitVec shape.width) : BitVec shape.width := foldSwap shape src 0

-- CORE: a byte insertion reads the old destination only outside the inserted byte.
theorem get_writeLane {w i : Nat} (src dst : BitVec w) (lane : Nat × Nat) (hi : i < w) :
    (writeLane src lane dst).getLsbD i =
      if lane.2 ≤ i ∧ i < lane.2 + 8 then src.getLsbD (lane.1 + (i - lane.2)) else dst.getLsbD i := by
  simp only [writeLane, Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases lo : i < lane.2
  · have hn : ¬ lane.2 ≤ i := by omega
    simp [lo, hn]
  by_cases hi' : i < lane.2 + 8
  · have h₁ : lane.2 ≤ i := by omega
    have h₂ : i - lane.2 < 8 := by omega
    have h₃ : i - lane.2 < w := by omega
    simp [lo, hi', h₁, h₂, h₃]
  · have h₂ : ¬ i - lane.2 < 8 := by omega
    simp [lo, hi', h₂]

private theorem foldSameAt {w i : Nat} (src l r : BitVec w) (hi : i < w) (ls : List (Nat × Nat))
    (h : l.getLsbD i = r.getLsbD i ∨ ∃ p ∈ ls, p.2 ≤ i ∧ i < p.2 + 8) :
    (ls.foldl (fun dst lane => writeLane src lane dst) l).getLsbD i =
      (ls.foldl (fun dst lane => writeLane src lane dst) r).getLsbD i := by
  induction ls generalizing l r with
  | nil => simpa using h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with same | ⟨q, hq, hq'⟩
    · left; simp only [get_writeLane _ _ _ hi, same]
    · rcases List.mem_cons.mp hq with rfl | inTail
      · left; simp only [get_writeLane _ _ _ hi, hq', and_true, ↓reduceIte]
      · exact Or.inr ⟨q, inTail, hq'⟩

private theorem coverage (shape : Shape) :
    ∀ i : Fin shape.width, (lanes shape).any (fun p => decide (p.2 ≤ i.val ∧ i.val < p.2 + 8)) = true := by
  cases shape <;> decide

-- CORE: every byte is written, including the top byte of each container, so the model's seed is irrelevant.
theorem foldSwap_init (shape : Shape) (src init : BitVec shape.width) :
    foldSwap shape src init = swap shape src := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply foldSameAt _ _ _ hi
  right
  have h := coverage shape ⟨i, hi⟩
  simpa only [List.any_eq_true, decide_eq_true_eq] using h

end IsaWitness.Std.Forms.Reversal.Byte
