/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.DsbBody
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.DsbForms.Defs
import all IsaWitness.Std.Forms.System.DsbForms.Defs

@[expose] public section

/-! Exact DSB options, nXS feature check, pre-EOD draws and barrier effects. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System

namespace Dsb

private theorem field_crm (x : Fields) :
    (encode x).extractLsb' 8 4 = x.crm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xfffff0ff#32 = 0xd503309f#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_crm := field_crm x
  rw [h, field_crm] at h_crm
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 8 4⟩, ?_⟩
  replace h : word &&& 0xfffff0ff#32 = 0xd503309f#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 197 (decode_dsb_aarch64_instrs_system_barriers_dsb 0#2 x.crm) := by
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
  have slice_0_5 : (encode x).extractLsb' 0 5 = 31#5 := by
    exact sliceOfMask (lo := 0) (len := 5) (encode_mask x) (by decide)
  have slice_0_6 : (encode x).extractLsb' 0 6 = 31#6 := by
    exact sliceOfMask (lo := 0) (len := 6) (encode_mask x) (by decide)
  have slice_0_8 : (encode x).extractLsb' 0 8 = 159#8 := by
    exact sliceOfMask (lo := 0) (len := 8) (encode_mask x) (by decide)
  have slice_4_1 : (encode x).extractLsb' 4 1 = 1#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_5_2 : (encode x).extractLsb' 5 2 = 0#2 := by
    exact sliceOfMask (lo := 5) (len := 2) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872499#20 := by
    exact sliceOfMask (lo := 12) (len := 20) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 1704#11 := by
    exact sliceOfMask (lo := 21) (len := 11) (encode_mask x) (by decide)
  have slice_24_7 : (encode x).extractLsb' 24 7 = 85#7 := by
    exact sliceOfMask (lo := 24) (len := 7) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 213#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have slice_25_7 : (encode x).extractLsb' 25 7 = 106#7 := by
    exact sliceOfMask (lo := 25) (len := 7) (encode_mask x) (by decide)
  have slice_26_6 : (encode x).extractLsb' 26 6 = 53#6 := by
    exact sliceOfMask (lo := 26) (len := 6) (encode_mask x) (by decide)
  have reject_6_3_7 : ((encode x).extractLsb' 6 3 == 7#3) = false := by
    exact rejectMaskedSlice (lo := 6) (hi := 8) (bit := 6) (7#3)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 5) (1023#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_993 : ((encode x).extractLsb' 11 13 == 993#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 12) (993#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_2017 : ((encode x).extractLsb' 11 13 == 2017#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 12) (2017#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 12) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3512256 : ((encode x).extractLsb' 10 22 == 3512256#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3512256#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1756129 : ((encode x).extractLsb' 11 21 == 1756129#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 12) (1756129#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 12
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503229f : (encode x == 0xd503229f#32) = false := by
    apply rejectWord _ _ 12
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_0_6, slice_0_8, slice_4_1, slice_5_2, slice_12_20, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_6_3_7, reject_0_10_1023, reject_11_13_993, reject_11_13_2017, reject_8_24_13959972, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_10_22_3512256, reject_11_21_1756129, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d6bf03e0, field_crm,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private noncomputable def model (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_barriers_dsb (aliasOf x.crm) (parameters x.crm).1 false (parameters x.crm).2

def exec : BtiStep.ExecSpec Fields where
  prog x := DsbBody.prog (aliasOf x.crm) (parameters x.crm).1 false (parameters x.crm).2
  reads := DsbBody.reads
  prog_reads _ := DsbBody.prog_reads _ _ _ _
  bti_reads _ h := List.mem_append_right _ h

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro _ s ready
  exact (DsbBody.prog_run _ _ _ _ s ready).symm

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4098, 4099, 4100] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  simp only [decode_dsb_aarch64_instrs_system_barriers_dsb, aliasOf, parameters, domain, model,
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    BtiStep.bumpsState, List.foldl, bumpState, bind, EStateM.bind, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure,
    get, getThe, MonadStateOf.get, EStateM.get]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [4098, 4099, 4100] encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier, .failDsbTransaction]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
end Dsb

namespace DsbNxs

private theorem field_imm2 (x : Fields) :
    (encode x).extractLsb' 10 2 = x.imm2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xfffff3ff#32 = 0xd503323f#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_imm2 := field_imm2 x
  rw [h, field_imm2] at h_imm2
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 10 2⟩, ?_⟩
  replace h : word &&& 0xfffff3ff#32 = 0xd503323f#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 198 (decode_dsb_aarch64_instrs_system_barriers_dsb_nxs x.imm2) := by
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
  have slice_0_5 : (encode x).extractLsb' 0 5 = 31#5 := by
    exact sliceOfMask (lo := 0) (len := 5) (encode_mask x) (by decide)
  have slice_0_6 : (encode x).extractLsb' 0 6 = 63#6 := by
    exact sliceOfMask (lo := 0) (len := 6) (encode_mask x) (by decide)
  have slice_0_8 : (encode x).extractLsb' 0 8 = 63#8 := by
    exact sliceOfMask (lo := 0) (len := 8) (encode_mask x) (by decide)
  have slice_0_10 : (encode x).extractLsb' 0 10 = 575#10 := by
    exact sliceOfMask (lo := 0) (len := 10) (encode_mask x) (by decide)
  have slice_4_1 : (encode x).extractLsb' 4 1 = 1#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_6_3 : (encode x).extractLsb' 6 3 = 0#3 := by
    exact sliceOfMask (lo := 6) (len := 3) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872499#20 := by
    exact sliceOfMask (lo := 12) (len := 20) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 1704#11 := by
    exact sliceOfMask (lo := 21) (len := 11) (encode_mask x) (by decide)
  have slice_24_7 : (encode x).extractLsb' 24 7 = 85#7 := by
    exact sliceOfMask (lo := 24) (len := 7) (encode_mask x) (by decide)
  have slice_24_8 : (encode x).extractLsb' 24 8 = 213#8 := by
    exact sliceOfMask (lo := 24) (len := 8) (encode_mask x) (by decide)
  have slice_25_7 : (encode x).extractLsb' 25 7 = 106#7 := by
    exact sliceOfMask (lo := 25) (len := 7) (encode_mask x) (by decide)
  have slice_26_6 : (encode x).extractLsb' 26 6 = 53#6 := by
    exact sliceOfMask (lo := 26) (len := 6) (encode_mask x) (by decide)
  have reject_11_13_993 : ((encode x).extractLsb' 11 13 == 993#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 12) (993#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_2017 : ((encode x).extractLsb' 11 13 == 2017#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 12) (2017#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 9) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3512256 : ((encode x).extractLsb' 10 22 == 3512256#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 12) (3512256#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1756129 : ((encode x).extractLsb' 11 21 == 1756129#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 12) (1756129#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 9
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 12
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503229f : (encode x == 0xd503229f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 0
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have bit_8 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 8])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_9 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 9])) = BitVec.ofBool true := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_0_6, slice_0_8, slice_0_10, slice_4_1, slice_6_3, slice_12_20, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_11_13_993, reject_11_13_2017, reject_8_24_13959972, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_10_22_3512256, reject_11_21_1756129, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d6bf03e0, bit_8, bit_9, field_imm2,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads DsbBody.reads := by
  have eodRead : ∀ l ∈ BtiStep.btiReads, l ∈ DsbBody.reads := fun _ h => List.mem_append_right _ h
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_XS agree (by decide))
    (.bump (EodCases.eodW_reads eodRead _ (DsbBody.prog_reads _ _ _ _)))
    (EodCases.eodW_reads eodRead _ (.raise (fun _ _ _ => rfl)))

private theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_dsb_aarch64_instrs_system_barriers_dsb_nxs x.imm2 pre = (body bti x).run pre
  cases hf : featureAt pre.regs .FEAT_XS
  · simp only [decode_dsb_aarch64_instrs_system_barriers_dsb_nxs, HaveFeatXS, feature_run, hf, bind,
      EStateM.bind, Bool.not_false, ↓reduceIte, body, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre hb
      ready.aarch64 ready.aa64el0 rfl
  · let atEod := bumpState 4101 pre
    have cfg : ReadyBtiStep.ExecutionConfig atEod.regs := ReadyBtiStep.preparedConfig ready form.seeIndex [4101]
    simp only [decode_dsb_aarch64_instrs_system_barriers_dsb_nxs, HaveFeatXS, feature_run, hf, bind,
      EStateM.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, Prog.run_bump,
      occLabel_run, undefined_MBReqDomain, internal_pick_at, PreSail.internal_pick_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
    exact EodCases.eod_bind bti _ _ atEod hb cfg.aarch64 cfg.aa64el0
      (DsbBody.prog_run .DSBAlias_DSB (domain x.imm2) true .MBReqTypes_All atEod cfg).symm

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] DsbBody.reads (by exact body_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier, .failDsbTransaction]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
end DsbNxs
end IsaWitness.Std.Forms.System
