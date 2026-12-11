/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Features

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.BitMasks

def length (N : BitVec 1) (imms : BitVec 6) : Int :=
  HighestSetBit (N +++ ~~~imms)

def levelMask (len : Int) : BitVec 6 :=
  Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked len)) 6

def invalidImmediate (immediate : Bool) (imms : BitVec 6) (levels : BitVec 6) : Bool :=
  immediate && ((imms &&& levels) == levels)

def elementSize (len : Int) : Int := Int.shiftl 1 (Sail.Int.toNatChecked len)

def elementIndex (len difference : Int) : Nat :=
  (integer_subrange difference (len - 1) 0).toNat

def masks (N : BitVec 1) (imms immr : BitVec 6) (immediate : Bool) (width : Nat) :
    Option (BitVec width × BitVec width) :=
  let len := length N imms
  let levels := levelMask len
  if len < 1 then none
  else if invalidImmediate immediate imms levels then none
  else
    let s : Int := (imms &&& levels).toNat
    let r : Int := (immr &&& levels).toNat
    let esize := elementSize len
    let d := elementIndex len (s - r)
    let welem : BitVec (Sail.Int.toNatChecked esize) :=
      Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked (s + 1))) (Sail.Int.toNatChecked esize)
    let telem : BitVec (Sail.Int.toNatChecked esize) :=
      Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked ((d : Int) + 1))) (Sail.Int.toNatChecked esize)
    let count := Sail.Int.toNatChecked (Int.ediv width (Sail.Int.toNatChecked esize))
    some (Sail.BitVec.castWidth (Sail.BitVec.replicateBits (ROR welem (Sail.Int.toNatChecked r)) count),
      Sail.BitVec.castWidth (Sail.BitVec.replicateBits telem count))

-- CORE: highest-set-bit bounds of the seven-bit mask descriptor.
private theorem length_bounds_finite : ∀ n : Fin 2, ∀ s : Fin 64,
    let a := length (BitVec.ofFin n) (BitVec.ofFin s)
    a ≤ 6 ∧ (n = 0 → a ≤ 5) := by decide +kernel

private theorem length_bounds (n : BitVec 1) (s : BitVec 6) :
    length n s ≤ 6 ∧ (n = 0#1 → length n s ≤ 5) := by
  refine ⟨(length_bounds_finite n.toFin s.toFin).1, ?_⟩
  intro h
  subst n
  exact (length_bounds_finite (0 : Fin 2) s.toFin).2 rfl

private theorem length_to_size (length : Int) (h : 1 ≤ length) (h6 : length ≤ 6) :
    elementSize length = (2 ^ length.toNat : Nat) := by
  have casesLen : length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 ∨ length = 5 ∨ length = 6 := by omega
  rcases casesLen with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem levelMask_bound (len : Int) (h : 1 ≤ len) (h6 : len ≤ 6) :
    (levelMask len).toNat < 2 ^ len.toNat := by
  have hn : 0 ≤ len := by omega
  have hl : len.toNat ≤ 6 := by omega
  unfold levelMask
  rw [Sail.Int.toNatChecked_of_nonneg _ hn]
  change ((Ones (n := len.toNat)).setWidth 6).toNat < 2 ^ len.toNat
  rw [BitVec.toNat_setWidth_of_le hl]
  exact (Ones (n := len.toNat)).isLt

private theorem elementIndex_bound (len difference : Int) (h : 1 ≤ len) :
    elementIndex len difference < 2 ^ len.toNat := by
  have eq : Sail.Int.toNatChecked (len - 1 - 0 + 1) = len.toNat := by
    rw [show len - 1 - 0 + 1 = len by omega, Sail.Int.toNatChecked_of_nonneg _ (by omega)]
  unfold elementIndex
  have bounded := (integer_subrange difference (len - 1) 0).isLt
  simpa only [eq] using bounded

private theorem width_fits (len : Int) (width : Nat) (hlo : 1 ≤ len)
    (hwidth : (width = 64 ∧ len ≤ 6) ∨ (width = 32 ∧ len ≤ 5)) :
    (elementSize len ≤ (width : Int)) ∧ elementSize len * ((width : Int) / elementSize len) = (width : Int) := by
  rcases hwidth with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · have casesLen : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 ∨ len = 6 := by omega
    rcases casesLen with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have casesLen : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 := by omega
    rcases casesLen with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem model_length (N : BitVec 1) (imms : BitVec 6) :
    HighestSetBit (N +++ ~~~imms) = length N imms := rfl

private theorem model_levelMask (len : Int) :
    Sail.BitVec.zeroExtend (Ones (n := Sail.Int.toNatChecked len)) 6 = levelMask len := rfl

private theorem model_elementSize (len : Int) :
    Int.shiftl 1 (Sail.Int.toNatChecked len) = elementSize len := rfl

private theorem model_elementIndex (len diff : Int) :
    (integer_subrange diff (len - 1) 0).toNat = elementIndex len diff := rfl

private theorem model_invalidImmediate (imm : Bool) (imms levels : BitVec 6) :
    (imm && ((imms &&& levels) == levels)) = invalidImmediate imm imms levels := rfl

theorem decodeMasks_run (N : BitVec 1) (imms immr : BitVec 6) (imm : Bool) (width : Nat)
    (formWidth : width = 64 ∨ (width = 32 ∧ N = 0#1)) (state : IsaWitness.Std.State) :
    DecodeBitMasks N imms immr imm width state =
      match masks N imms immr imm width with
      | none => sailThrow (.Error_Undefined ()) state
      | some val => .ok val state := by
  let len := length N imms
  by_cases invalid : len < 1
  · have badLen : (len <b 1) = true := decide_eq_true invalid
    simp (config := {decide := true}) only [DecodeBitMasks, masks, model_length, ← show len = length N imms from rfl,
      badLen, invalid, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
      sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw]
  · have hlo : 1 ≤ len := by omega
    have h6 : len ≤ 6 := (length_bounds N imms).1
    have hwidth := width_fits len width hlo (by
      rcases formWidth with e | ⟨e, hN⟩
      · exact Or.inl ⟨e, h6⟩
      · exact Or.inr ⟨e, (length_bounds N imms).2 hN⟩)
    have sBound : (imms &&& levelMask len).toNat < 2 ^ len.toNat := by
      rw [BitVec.toNat_and]
      exact Nat.and_lt_two_pow _ (levelMask_bound len hlo h6)
    have dBound := elementIndex_bound len
      ((↑(imms &&& levelMask len).toNat : Int) - ↑(immr &&& levelMask len).toNat) hlo
    have firstAssert : ((width : Int) ≥b elementSize len) = true := decide_eq_true hwidth.1
    have secondAssert : ((6 : Int) ≥b len) = true := decide_eq_true h6
    have sAssert : (elementSize len ≥b ((↑(imms &&& levelMask len).toNat : Int) + 1)) = true := by
      apply decide_eq_true
      rw [length_to_size len hlo h6]
      omega
    have dAssert : (elementSize len ≥b ((↑(elementIndex len
        ((↑(imms &&& levelMask len).toNat : Int) - ↑(immr &&& levelMask len).toNat)) : Int) + 1)) = true := by
      apply decide_eq_true
      rw [length_to_size len hlo h6]
      omega
    have divisionAssert : (elementSize len * Int.ediv (width : Int) (elementSize len) == (width : Int)) = true :=
      beq_iff_eq.mpr hwidth.2
    have goodLen : (len <b 1) = false := decide_eq_false invalid
    by_cases reserved : invalidImmediate imm imms (levelMask len) = true <;>
      simp (config := {decide := true}) only [DecodeBitMasks, masks, model_length, model_levelMask, model_elementSize, model_elementIndex,
        model_invalidImmediate, ← show len = length N imms from rfl, invalid, goodLen, Bool.false_eq_true, ↓reduceIte, firstAssert,
        secondAssert, sAssert, dAssert, divisionAssert, reserved, ArmFull.assert, PreSail.assert,
        bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq, sailThrow, PreSail.sailThrow, throw,
        MonadExceptOf.throw, EStateM.throw] <;> rfl

#print axioms decodeMasks_run

end IsaWitness.Std.BitMasks
