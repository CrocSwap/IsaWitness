/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.LdstRouting.Defs
import all IsaWitness.Std.Base.Decode.LdstRouting.Defs
public import IsaWitness.Std.Base.Decode.SimdRouting

public section

/-! # LOAD/STORE decoder routing

The class-specific half of routing a LOAD/STORE word through the frozen decoder: the top-level selection
of `__DecodeA64_LoadStore` (op0 bit 27 set, bit 25 clear), its split into eight segments and a terminal one,
and the normalisations the generated segment proofs need beyond the SIMD ones. Route tables, arms and
certificates are the class-agnostic ones of `Decode/SimdRouting`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode.SimdRouting
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Decode.LdstRouting

theorem restrictTop {word mask value : BitVec 32} (pinned : word &&& mask = value)
    (included : mask &&& topMask = topMask) (selected : value &&& topMask = topValue) :
    word &&& topMask = topValue := by
  calc
    word &&& topMask = word &&& (mask &&& topMask) := by rw [included]
    _ = (word &&& mask) &&& topMask := (BitVec.and_assoc _ _ _).symm
    _ = topValue := by rw [pinned, selected]

theorem decodeTop {real : Type} [Sail.SailReal real] (pc : Int) (word : BitVec 32)
    (top : word &&& topMask = topValue) :
    (__DecodeA64 (real := real) pc word : SailM Unit) = __DecodeA64_LoadStore pc word := by
  have z : (word.extractLsb' 25 4 == 0#4) = false :=
    Guard.determine_sound (.slice 25 4 0#4) top (by decide +kernel)
  have one : (word.extractLsb' 25 4 == 1#4) = false :=
    Guard.determine_sound (.slice 25 4 1#4) top (by decide +kernel)
  have two : (word.extractLsb' 25 4 == 2#4) = false :=
    Guard.determine_sound (.slice 25 4 2#4) top (by decide +kernel)
  have three : (word.extractLsb' 25 4 == 3#4) = false :=
    Guard.determine_sound (.slice 25 4 3#4) top (by decide +kernel)
  have imm : (word.extractLsb' 26 3 == 4#3) = false :=
    Guard.determine_sound (.slice 26 3 4#3) top (by decide +kernel)
  have branch : (word.extractLsb' 26 3 == 5#3) = false :=
    Guard.determine_sound (.slice 26 3 5#3) top (by decide +kernel)
  have ld27 : (word.extractLsb' 27 1 == 1#1) = true :=
    Guard.determine_sound (.slice 27 1 1#1) top (by decide +kernel)
  have ld25 : (word.extractLsb' 25 1 == 0#1) = true :=
    Guard.determine_sound (.slice 25 1 0#1) top (by decide +kernel)
  simp only [__DecodeA64, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq,
    Nat.reduceSub, Nat.reduceAdd, z, one, two, three, imm, branch, ld27, ld25, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte]

theorem decodeSegments (pc : Int) (word : BitVec 32) :
    (__DecodeA64_LoadStore pc word : SailM Unit) =
      runSegments (__DecodeA64_LoadStore__seg8 pc word)
        [__DecodeA64_LoadStore__seg0 pc word, __DecodeA64_LoadStore__seg1 pc word,
         __DecodeA64_LoadStore__seg2 pc word, __DecodeA64_LoadStore__seg3 pc word,
         __DecodeA64_LoadStore__seg4 pc word, __DecodeA64_LoadStore__seg5 pc word,
         __DecodeA64_LoadStore__seg6 pc word, __DecodeA64_LoadStore__seg7 pc word] := by
  rfl

/-! Normalisations for the PRFM (register) arm, whose guard nests a test of `Rt<4:3>`. -/

theorem nestedGuard (a b : Bool) (x : SailM Bool) :
    (if a = true then (if b = true then x else pure false) else pure false) =
      (if (a && b) = true then x else pure false) := by
  cases a <;> cases b <;> rfl

theorem iteTrueFalse (c : Bool) : (if c = true then true else false) = c := by
  cases c <;> rfl

theorem slice0Extract (w : BitVec 32) : (Sail.BitVec.slice w 0 5).extractLsb' 3 2 = w.extractLsb' 3 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h5 : 3 + i < 5 := by omega
  simp [Sail.BitVec.slice, BitVec.getLsbD_extractLsb', h5]

/-- Distributes a continuation over an inline test, as the model's do-notation join points do (the
CONSTRAINED UNPREDICTABLE checks inside some LOAD/STORE arms). -/
theorem iteBind (c : Prop) [Decidable c] (a b : SailM Unit) :
    ((if c then a else b) >>= fun _ => (pure false : SailM Bool)) =
      if c then (a >>= fun _ => pure false) else (b >>= fun _ => pure false) := by
  split <;> rfl

#print axioms decodeTop
#print axioms slice0Extract
end IsaWitness.Std.Decode.LdstRouting
