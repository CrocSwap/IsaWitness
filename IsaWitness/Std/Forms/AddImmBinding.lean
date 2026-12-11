/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

/-! Exact dispatch of ADD (immediate), 64-bit, to its decode function. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Forms.AddImm

def addWord (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 := ((((290#9 +++ sh) +++ imm12) +++ Rn) +++ Rd)

theorem addBits_0_5 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 0 5 = Rd := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 0 5 = (Rd).extractLsb' 0 5 :=
      BitVec.extractLsb'_append_eq_of_add_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_5_5 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 5 5 = Rn := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 5 5 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 0 5 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 0 5 = (Rn).extractLsb' 0 5 :=
      BitVec.extractLsb'_append_eq_of_add_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_10_12 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 10 12 = imm12 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 10 12 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 5 12 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 5 12 = (((290#9 +++ sh) +++ imm12)).extractLsb' 0 12 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 0 12 = (imm12).extractLsb' 0 12 :=
      BitVec.extractLsb'_append_eq_of_add_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_22_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 22 1 = sh := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 22 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 17 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 17 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 12 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 12 1 = ((290#9 +++ sh)).extractLsb' 0 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 0 1 = (sh).extractLsb' 0 1 :=
      BitVec.extractLsb'_append_eq_of_add_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_23_8 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 23 8 = 34#8 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 23 8 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 18 8 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 18 8 = (((290#9 +++ sh) +++ imm12)).extractLsb' 13 8 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 13 8 = ((290#9 +++ sh)).extractLsb' 1 8 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 1 8 = (290#9).extractLsb' 0 8 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_25_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 25 1 = 0#1 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 25 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 15 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 15 1 = ((290#9 +++ sh)).extractLsb' 3 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 3 1 = (290#9).extractLsb' 2 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_25_3 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 25 3 = 0#3 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 25 3 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 3 = (((290#9 +++ sh) +++ imm12)).extractLsb' 15 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 15 3 = ((290#9 +++ sh)).extractLsb' 3 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 3 3 = (290#9).extractLsb' 2 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_25_4 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 25 4 = 8#4 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 25 4 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 4 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 20 4 = (((290#9 +++ sh) +++ imm12)).extractLsb' 15 4 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 15 4 = ((290#9 +++ sh)).extractLsb' 3 4 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 3 4 = (290#9).extractLsb' 2 4 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_26_3 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 26 3 = 4#3 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 26 3 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 21 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 21 3 = (((290#9 +++ sh) +++ imm12)).extractLsb' 16 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 16 3 = ((290#9 +++ sh)).extractLsb' 4 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 4 3 = (290#9).extractLsb' 3 3 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_27_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 27 1 = 0#1 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 27 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 22 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 22 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 17 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 17 1 = ((290#9 +++ sh)).extractLsb' 5 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 5 1 = (290#9).extractLsb' 4 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_29_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 29 1 = 0#1 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 29 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 24 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 24 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 19 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 19 1 = ((290#9 +++ sh)).extractLsb' 7 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 7 1 = (290#9).extractLsb' 6 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_30_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 30 1 = 0#1 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 30 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 25 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 25 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 20 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 20 1 = ((290#9 +++ sh)).extractLsb' 8 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 8 1 = (290#9).extractLsb' 7 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBits_31_1 (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (addWord Rd Rn imm12 sh).extractLsb' 31 1 = 1#1 := by
  calc
    ((addWord Rd Rn imm12 sh)).extractLsb' 31 1 = ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 26 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (((290#9 +++ sh) +++ imm12) +++ Rn)) (xlo := Rd) (by decide)
    ((((290#9 +++ sh) +++ imm12) +++ Rn)).extractLsb' 26 1 = (((290#9 +++ sh) +++ imm12)).extractLsb' 21 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := ((290#9 +++ sh) +++ imm12)) (xlo := Rn) (by decide)
    (((290#9 +++ sh) +++ imm12)).extractLsb' 21 1 = ((290#9 +++ sh)).extractLsb' 9 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := (290#9 +++ sh)) (xlo := imm12) (by decide)
    ((290#9 +++ sh)).extractLsb' 9 1 = (290#9).extractLsb' 8 1 :=
      BitVec.extractLsb'_append_eq_of_le (xhi := 290#9) (xlo := sh) (by decide)
    _ = _ := by first | rfl | exact BitVec.extractLsb'_eq_self
theorem addBinding (word : BitVec 32) (Rd : BitVec 5) (Rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1)
    (encoding : word = (addWord Rd Rn imm12 sh)) : Binding word 18 (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh 0#1 0#1 1#1) := by
  subst word
  constructor
  intro real realInstance pc s ready
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.slice, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, pure_bind, beq_self_eq_true, BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, addBits_25_1 Rd Rn imm12 sh, addBits_25_3 Rd Rn imm12 sh, addBits_25_4 Rd Rn imm12 sh, addBits_26_3 Rd Rn imm12 sh, addBits_27_1 Rd Rn imm12 sh, addBits_31_1 Rd Rn imm12 sh]
  rw [ArmFull.Functions.__DecodeA64_DataProcImm]
  simp (config := {decide := true}) only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.slice, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, pure_bind, beq_self_eq_true, BitVec.reduceBEq, Nat.reduceSub, Nat.reduceAdd, addBits_23_8 Rd Rn imm12 sh]
  show EStateM.bind _ _ s = _
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply, ready, ite_true] <;>
    simp only [BitVec.slice, addBits_0_5 Rd Rn imm12 sh, addBits_5_5 Rd Rn imm12 sh, addBits_10_12 Rd Rn imm12 sh, addBits_22_1 Rd Rn imm12 sh, addBits_29_1 Rd Rn imm12 sh, addBits_30_1 Rd Rn imm12 sh, addBits_31_1 Rd Rn imm12 sh] <;> rfl
end IsaWitness.Std.Forms.AddImm
