/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Forms.System.Sysp.Defs

@[expose] public section

/-! Exact paired system access, preserving the feature and register-pair checks. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.Sysp

private theorem field_op1 (x : Fields) :
    (encode x).extractLsb' 16 3 = x.op1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_crn (x : Fields) :
    (encode x).extractLsb' 12 4 = x.crn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_crm (x : Fields) :
    (encode x).extractLsb' 8 4 = x.crm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_op2 (x : Fields) :
    (encode x).extractLsb' 5 3 = x.op2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rt (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xfff80000#32 = 0xd5480000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_op1 := field_op1 x
  rw [h, field_op1] at h_op1
  have h_crn := field_crn x
  rw [h, field_crn] at h_crn
  have h_crm := field_crm x
  rw [h, field_crm] at h_crm
  have h_op2 := field_op2 x
  rw [h, field_op2] at h_op2
  have h_rt := field_rt x
  rw [h, field_rt] at h_rt
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 3, word.extractLsb' 12 4, word.extractLsb' 8 4, word.extractLsb' 5 3, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xfff80000#32 = 0xd5480000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) :
    Binding (encode x) 1006 (decode_sysp_aarch64_instrs_system_sysops_128 x.rt x.op2 x.crm x.crn x.op1 0#1) := by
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
  have slice_19_13 : (encode x).extractLsb' 19 13 = 6825#13 := by
    exact sliceOfMask (lo := 19) (len := 13) (encode_mask x) (by decide)
  have slice_20_12 : (encode x).extractLsb' 20 12 = 3412#12 := by
    exact sliceOfMask (lo := 20) (len := 12) (encode_mask x) (by decide)
  have slice_21_1 : (encode x).extractLsb' 21 1 = 0#1 := by
    exact sliceOfMask (lo := 21) (len := 1) (encode_mask x) (by decide)
  have slice_21_11 : (encode x).extractLsb' 21 11 = 1706#11 := by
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
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 20) (993#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_13_2017 : ((encode x).extractLsb' 11 13 == 2017#13) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 23) (bit := 20) (2017#13)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 19) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3489992 : ((encode x).extractLsb' 10 22 == 3489992#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 19) (3489992#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3508160 : ((encode x).extractLsb' 10 22 == 3508160#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 20) (3508160#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3510208 : ((encode x).extractLsb' 10 22 == 3510208#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 20) (3510208#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_10_22_3512256 : ((encode x).extractLsb' 10 22 == 3512256#22) = false := by
    exact rejectMaskedSlice (lo := 10) (hi := 31) (bit := 20) (3512256#22)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1756129 : ((encode x).extractLsb' 11 21 == 1756129#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 20) (1756129#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_11_21_1758177 : ((encode x).extractLsb' 11 21 == 1758177#21) = false := by
    exact rejectMaskedSlice (lo := 11) (hi := 31) (bit := 20) (1758177#21)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872498 : ((encode x).extractLsb' 12 20 == 872498#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 19) (872498#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_12_20_872499 : ((encode x).extractLsb' 12 20 == 872499#20) = false := by
    exact rejectMaskedSlice (lo := 12) (hi := 31) (bit := 19) (872499#20)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503229f : (encode x == 0xd503229f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50330ff : (encode x == 0xd50330ff#32) = false := by
    apply rejectWord _ _ 19
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 20
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 20
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_19_13, slice_20_12, slice_21_1, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_11_13_993, reject_11_13_2017, reject_8_24_13959972, reject_10_22_3489992, reject_10_22_3508160, reject_10_22_3510208, reject_10_22_3512256, reject_11_21_1756129, reject_11_21_1758177, reject_12_20_872498, reject_12_20_872499, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d50330ff, reject_word_d69f03e0, reject_word_d6bf03e0, field_rt, field_op2, field_crm, field_crn, field_op1,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem oddPair_eq (rt : BitVec 5) :
    oddPair rt = ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access rt 0]) == 1#1) && (rt != 31#5)) := rfl

private noncomputable def modelFinish (x : Fields) : SailM Unit := do
  (access x).run
  (dispatch x).run

private theorem finish_run (x : Fields) (s : State) : (finish x).run s = modelFinish x s := by
  unfold finish modelFinish
  rw [beforeCall_run]
  have dispatchRun (t : State) : ((callBody dispatch).prog x).run t = (dispatch x).run t :=
    callBody_run dispatch x t
  simp only [bind, EStateM.bind, dispatchRun]

private theorem fullBody_reads (bti : Bool) (x : Fields) : (fullBody bti x).Reads reads := by
  have eodRead : ∀ l ∈ BtiStep.btiReads, l ∈ reads := fun _ h => List.mem_cons_of_mem _ h
  have undefReads : undefinedExit.Reads reads := .raise (fun _ _ _ => rfl)
  have finishReads : (finish x).Reads reads :=
    .call (fun _ _ _ => rfl) (fun _ => .call (fun _ _ _ => rfl) (fun _ => .done))
  unfold fullBody
  have selectedReads : (if oddPair x.rt then undefinedExit else finish x).Reads reads := by
    cases h : oddPair x.rt
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using finishReads
    · simpa only [h, ↓reduceIte] using undefReads
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_SYSINSTR128 agree (by decide))
    (EodCases.eodW_reads eodRead _ selectedReads) (EodCases.eodW_reads eodRead _ undefReads)

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_sysp_aarch64_instrs_system_sysops_128 x.rt x.op2 x.crm x.crn x.op1 0#1 pre = (fullBody bti x).run pre
  cases hf : featureAt pre.regs .FEAT_SYSINSTR128
  · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
      Bool.not_false, ↓reduceIte, fullBody, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
      hb ready.aarch64 ready.aa64el0 rfl
  · cases hp : oddPair x.rt
    · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, fullBody, Prog.run_test, ← oddPair_eq, hp]
      exact EodCases.eod_bind bti (modelFinish x) (finish x) pre
        hb ready.aarch64 ready.aa64el0 (finish_run x pre).symm
    · simp only [decode_sysp_aarch64_instrs_system_sysops_128, HaveSysInstr128, feature_run, hf, bind, EStateM.bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, fullBody, Prog.run_test, ← oddPair_eq, hp]
      exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
        hb ready.aarch64 ready.aa64el0 rfl

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] reads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys, .sysInstr128]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec
end IsaWitness.Std.Forms.System.Sysp
