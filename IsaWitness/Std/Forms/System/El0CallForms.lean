/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.El0Calls
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.El0CallForms.Defs
import all IsaWitness.Std.Forms.System.El0CallForms.Defs

@[expose] public section

/-! Exact EL0 HVC and SMC, including SMC's unused initial Sail choices. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System

namespace Hvc

private theorem field_imm16 (x : Fields) :
    (encode x).extractLsb' 5 16 = x.imm16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 16 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xffe0001f#32 = 0xd4000002#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_imm16 := field_imm16 x
  rw [h, field_imm16] at h_imm16
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 5 16⟩, ?_⟩
  replace h : word &&& 0xffe0001f#32 = 0xd4000002#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 479 (decode_hvc_aarch64_instrs_system_exceptions_runtime_hvc x.imm16) := by
  constructor
  intro real _ pc s ready
  have tag_25_4 :
      (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb (encode x) 28 25)) =
        10#4 := sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide)
  have tag_26_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 28 26)) =
        5#3 := sliceOfMask (lo := 26) (len := 3) (encode_mask x) (by decide)
  have tag_25_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 27 25)) =
        2#3 := sliceOfMask (lo := 25) (len := 3) (encode_mask x) (by decide)
  have tag_25_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 25 25)) =
        0#1 := sliceOfMask (lo := 25) (len := 1) (encode_mask x) (by decide)
  have tag_27_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 27 27)) =
        0#1 := sliceOfMask (lo := 27) (len := 1) (encode_mask x) (by decide)
  have tag_31_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 31 31)) =
        1#1 := sliceOfMask (lo := 31) (len := 1) (encode_mask x) (by decide)
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [tag_25_4, tag_26_3, tag_25_3, tag_25_1, tag_27_1, tag_31_1,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have slice_0_5 : (encode x).extractLsb' 0 5 = 2#5 := by
    exact sliceOfMask (lo := 0) (len := 5) (encode_mask x) (by decide)
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 1696#11 := by
    exact sliceOfMask (lo := 21) (len := 11) (encode_mask x) (by decide)
  have slice_24_7 : (encode x).extractLsb' 24 7 = 84#7 := by
    exact sliceOfMask (lo := 24) (len := 7) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 212#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have slice_25_7 : (encode x).extractLsb' 25 7 = 106#7 := by
    exact sliceOfMask (lo := 25) (len := 7) (encode_mask x) (by decide)
  have slice_26_6 : (encode x).extractLsb' 26 6 = 53#6 := by
    exact sliceOfMask (lo := 26) (len := 6) (encode_mask x) (by decide)
  have reject_0_6_31 : ((encode x).extractLsb' 0 6 == 31#6) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 5) (bit := 0) (31#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_95 : ((encode x).extractLsb' 0 8 == 95#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 0) (95#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_159 : ((encode x).extractLsb' 0 8 == 159#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 0) (159#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_191 : ((encode x).extractLsb' 0 8 == 191#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 0) (191#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_575 : ((encode x).extractLsb' 0 10 == 575#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 0) (575#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 0) (1023#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_2017 : ((encode x).extractLsb' 11 13 == 2017#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 21) (2017#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 24) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 24) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 25) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 21) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3512256 : ((encode x).extractLsb' 10 22 == 3512256#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 22) (3512256#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1756129 : ((encode x).extractLsb' 11 21 == 1756129#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 22) (1756129#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1758177 : ((encode x).extractLsb' 11 21 == 1758177#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 23) (1758177#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872498 : ((encode x).extractLsb' 12 20 == 872498#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 24) (872498#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872499 : ((encode x).extractLsb' 12 20 == 872499#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 24) (872499#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503229f : (encode x == 0xd503229f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 1
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 1
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_4_1, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_0_6_31, reject_0_8_95, reject_0_8_159, reject_0_8_191, reject_0_10_575, reject_0_10_1023, reject_11_13_2017, reject_8_24_13959972, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_10_22_3512256, reject_11_21_1756129, reject_11_21_1758177, reject_12_20_872498, reject_12_20_872499, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d69f03e0, reject_word_d6bf03e0, field_imm16,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem exec_eq : BtiStep.ExecEq body exec := by
  intro x s el0
  exact El0Calls.hvc_run x.imm16 s el0

theorem decode_eq : BtiStep.DecodeEq encode body 479 [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Hvc

namespace Smc

private theorem field_imm16 (x : Fields) :
    (encode x).extractLsb' 5 16 = x.imm16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 16 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xffe0001f#32 = 0xd4000003#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_imm16 := field_imm16 x
  rw [h, field_imm16] at h_imm16
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 5 16⟩, ?_⟩
  replace h : word &&& 0xffe0001f#32 = 0xd4000003#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 846 (decode_smc_aarch64_instrs_system_exceptions_runtime_smc x.imm16) := by
  constructor
  intro real _ pc s ready
  have tag_25_4 :
      (Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb (encode x) 28 25)) =
        10#4 := sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide)
  have tag_26_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 28 26)) =
        5#3 := sliceOfMask (lo := 26) (len := 3) (encode_mask x) (by decide)
  have tag_25_3 :
      (Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb (encode x) 27 25)) =
        2#3 := sliceOfMask (lo := 25) (len := 3) (encode_mask x) (by decide)
  have tag_25_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 25 25)) =
        0#1 := sliceOfMask (lo := 25) (len := 1) (encode_mask x) (by decide)
  have tag_27_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 27 27)) =
        0#1 := sliceOfMask (lo := 27) (len := 1) (encode_mask x) (by decide)
  have tag_31_1 :
      (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (encode x) 31 31)) =
        1#1 := sliceOfMask (lo := 31) (len := 1) (encode_mask x) (by decide)
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := {decide := true}) only [tag_25_4, tag_26_3, tag_25_3, tag_25_1, tag_27_1, tag_31_1,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have slice_0_5 : (encode x).extractLsb' 0 5 = 3#5 := by
    exact sliceOfMask (lo := 0) (len := 5) (encode_mask x) (by decide)
  have slice_4_1 : (encode x).extractLsb' 4 1 = 0#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 1696#11 := by
    exact sliceOfMask (lo := 21) (len := 11) (encode_mask x) (by decide)
  have slice_24_7 : (encode x).extractLsb' 24 7 = 84#7 := by
    exact sliceOfMask (lo := 24) (len := 7) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 212#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have slice_25_7 : (encode x).extractLsb' 25 7 = 106#7 := by
    exact sliceOfMask (lo := 25) (len := 7) (encode_mask x) (by decide)
  have slice_26_6 : (encode x).extractLsb' 26 6 = 53#6 := by
    exact sliceOfMask (lo := 26) (len := 6) (encode_mask x) (by decide)
  have reject_0_6_31 : ((encode x).extractLsb' 0 6 == 31#6) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 5) (bit := 2) (31#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_95 : ((encode x).extractLsb' 0 8 == 95#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 2) (95#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_159 : ((encode x).extractLsb' 0 8 == 159#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 2) (159#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_191 : ((encode x).extractLsb' 0 8 == 191#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 2) (191#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_223 : ((encode x).extractLsb' 0 8 == 223#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 2) (223#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_575 : ((encode x).extractLsb' 0 10 == 575#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 2) (575#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 2) (1023#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_2017 : ((encode x).extractLsb' 11 13 == 2017#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 21) (2017#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 24) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 24) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 25) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 21) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3512256 : ((encode x).extractLsb' 10 22 == 3512256#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 22) (3512256#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1756129 : ((encode x).extractLsb' 11 21 == 1756129#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 22) (1756129#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1758177 : ((encode x).extractLsb' 11 21 == 1758177#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 23) (1758177#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872498 : ((encode x).extractLsb' 12 20 == 872498#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 24) (872498#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872499 : ((encode x).extractLsb' 12 20 == 872499#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 24) (872499#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_19_13_6816 : ((encode x).extractLsb' 19 13 == 6816#13) = false := by
    exact rejectMaskedSlice (lo := 19) (hi := 31) (bit := 24) (6816#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_3409 : ((encode x).extractLsb' 20 12 == 3409#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 24) (3409#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_3411 : ((encode x).extractLsb' 20 12 == 3411#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (3411#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_3413 : ((encode x).extractLsb' 20 12 == 3413#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 22) (3413#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_20_12_3415 : ((encode x).extractLsb' 20 12 == 3415#12) = false := by
    exact rejectMaskedSlice (lo := 20) (hi := 31) (bit := 21) (3415#12)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503229f : (encode x == 0xd503229f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50330ff : (encode x == 0xd50330ff#32) = false := by
    apply rejectWord _ _ 2
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_4_1, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_0_6_31, reject_0_8_95, reject_0_8_159, reject_0_8_191, reject_0_8_223, reject_0_10_575, reject_0_10_1023, reject_11_13_2017, reject_8_24_13959972, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_10_22_3512256, reject_11_21_1756129, reject_11_21_1758177, reject_12_20_872498, reject_12_20_872499, reject_19_13_6816, reject_20_12_3409, reject_20_12_3411, reject_20_12_3413, reject_20_12_3415, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d50330ff, reject_word_d69f03e0, reject_word_d6bf03e0, field_imm16,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem exec_eq : BtiStep.ExecEq body exec := by
  intro x s el0
  exact El0Calls.smc_run x.imm16 s el0

theorem decode_eq : BtiStep.DecodeEq encode body 846 [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := BtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Smc

end IsaWitness.Std.Forms.System
