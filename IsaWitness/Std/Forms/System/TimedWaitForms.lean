/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.TimedWaitBody
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Forms.System.TimedWaitForms.Defs
import all IsaWitness.Std.Forms.System.TimedWaitForms.Defs

@[expose] public section

/-! Exact timed WFx decoder and execution witnesses. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System

namespace Wfet

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xffffffe0#32 = 0xd5031000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xffffffe0#32 = 0xd5031000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 1028 (decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet x.rd) := by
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
  have slice_5_27 : (encode x).extractLsb' 5 27 = 111679616#27 := by
    exact sliceOfMask (lo := 5) (len := 27) (encode_mask x) (by decide)
  have slice_6_3 : (encode x).extractLsb' 6 3 = 0#3 := by
    exact sliceOfMask (lo := 6) (len := 3) (encode_mask x) (by decide)
  have slice_8_24 : (encode x).extractLsb' 8 24 = 13959952#24 := by
    exact sliceOfMask (lo := 8) (len := 24) (encode_mask x) (by decide)
  have slice_10_22 : (encode x).extractLsb' 10 22 = 3489988#22 := by
    exact sliceOfMask (lo := 10) (len := 22) (encode_mask x) (by decide)
  have slice_11_13 : (encode x).extractLsb' 11 13 = 98#13 := by
    exact sliceOfMask (lo := 11) (len := 13) (encode_mask x) (by decide)
  have slice_11_21 : (encode x).extractLsb' 11 21 = 1744994#21 := by
    exact sliceOfMask (lo := 11) (len := 21) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 1#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872497#20 := by
    exact sliceOfMask (lo := 12) (len := 20) (encode_mask x) (by decide)
  have slice_19_13 : (encode x).extractLsb' 19 13 = 6816#13 := by
    exact sliceOfMask (lo := 19) (len := 13) (encode_mask x) (by decide)
  have slice_20_12 : (encode x).extractLsb' 20 12 = 3408#12 := by
    exact sliceOfMask (lo := 20) (len := 12) (encode_mask x) (by decide)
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
  have reject_0_8_95 : ((encode x).extractLsb' 0 8 == 95#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 6) (95#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_159 : ((encode x).extractLsb' 0 8 == 159#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 7) (159#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_191 : ((encode x).extractLsb' 0 8 == 191#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 5) (191#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_223 : ((encode x).extractLsb' 0 8 == 223#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 6) (223#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_575 : ((encode x).extractLsb' 0 10 == 575#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 5) (575#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 5) (1023#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 12
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 12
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
    apply rejectWord _ _ 7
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
    apply rejectWord _ _ 9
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
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50322df : (encode x == 0xd50322df#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503251f : (encode x == 0xd503251f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503307f : (encode x == 0xd503307f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50330ff : (encode x == 0xd50330ff#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have bit_8 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 8])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_9 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 9])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_10 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 10])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_11 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 11])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_5_27, slice_6_3, slice_8_24, slice_10_22, slice_11_13, slice_11_21, slice_12_4, slice_12_20, slice_19_13, slice_20_12, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_0_8_95, reject_0_8_159, reject_0_8_191, reject_0_8_223, reject_0_10_575, reject_0_10_1023, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d503307f, reject_word_d50330ff, reject_word_d69f03e0, reject_word_d6bf03e0, bit_8, bit_9, bit_10, bit_11, field_rd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem fullBody_reads (bti : Bool) (x : Fields) :
    (fullBody bti x).Reads TimedWaitBody.reads := by
  have btiRead : ∀ l ∈ BtiStep.btiReads, l ∈ TimedWaitBody.reads := by
    intro l h
    exact List.mem_append_left _ (List.mem_append_right _ h)
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_WFxT agree (by decide))
    (EodCases.eodW_reads btiRead _ (TimedWaitBody.prog_reads _ _))
    (EodCases.eodW_reads btiRead _ (.raise (fun _ _ _ => rfl)))

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet x.rd pre = (fullBody bti x).run pre
  cases hf : featureAt pre.regs .FEAT_WFxT
  · simp only [decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_false,
      ↓reduceIte, fullBody, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
      hb ready.aarch64 ready.aa64el0 rfl
  · simp only [decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_true,
      ↓reduceIte, fullBody, Prog.run_test, Sail.Int.toNatChecked]
    exact EodCases.eod_bind bti (execute_aarch64_instrs_system_sysinstwithreg_wfet x.rd.toNat) (TimedWaitBody.prog false x.rd) pre
      hb ready.aarch64 ready.aa64el0 (TimedWaitBody.prog_run false x.rd pre).symm

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] TimedWaitBody.reads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .timedWait]
  calls_ok := by effects_cases
  choices := [514]
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec

end Wfet

namespace Wfit

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xffffffe0#32 = 0xd5031020#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xffffffe0#32 = 0xd5031020#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    Binding (encode x) 1029 (decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit x.rd) := by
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
  have slice_5_27 : (encode x).extractLsb' 5 27 = 111679617#27 := by
    exact sliceOfMask (lo := 5) (len := 27) (encode_mask x) (by decide)
  have slice_6_3 : (encode x).extractLsb' 6 3 = 0#3 := by
    exact sliceOfMask (lo := 6) (len := 3) (encode_mask x) (by decide)
  have slice_8_24 : (encode x).extractLsb' 8 24 = 13959952#24 := by
    exact sliceOfMask (lo := 8) (len := 24) (encode_mask x) (by decide)
  have slice_10_22 : (encode x).extractLsb' 10 22 = 3489988#22 := by
    exact sliceOfMask (lo := 10) (len := 22) (encode_mask x) (by decide)
  have slice_11_13 : (encode x).extractLsb' 11 13 = 98#13 := by
    exact sliceOfMask (lo := 11) (len := 13) (encode_mask x) (by decide)
  have slice_11_21 : (encode x).extractLsb' 11 21 = 1744994#21 := by
    exact sliceOfMask (lo := 11) (len := 21) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 1#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872497#20 := by
    exact sliceOfMask (lo := 12) (len := 20) (encode_mask x) (by decide)
  have slice_19_13 : (encode x).extractLsb' 19 13 = 6816#13 := by
    exact sliceOfMask (lo := 19) (len := 13) (encode_mask x) (by decide)
  have slice_20_12 : (encode x).extractLsb' 20 12 = 3408#12 := by
    exact sliceOfMask (lo := 20) (len := 12) (encode_mask x) (by decide)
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
  have reject_0_6_31 : ((encode x).extractLsb' 0 6 == 31#6) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 5) (bit := 5) (31#6)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_95 : ((encode x).extractLsb' 0 8 == 95#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 5) (95#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_159 : ((encode x).extractLsb' 0 8 == 159#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 5) (159#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_191 : ((encode x).extractLsb' 0 8 == 191#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 7) (191#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_223 : ((encode x).extractLsb' 0 8 == 223#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 5) (223#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_575 : ((encode x).extractLsb' 0 10 == 575#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 9) (575#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 6) (1023#10)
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
    apply rejectWord _ _ 12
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
    apply rejectWord _ _ 9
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
  have reject_word_d503307f : (encode x == 0xd503307f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50330ff : (encode x == 0xd50330ff#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d6bf03e0 : (encode x == 0xd6bf03e0#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have bit_8 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 8])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_9 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 9])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_10 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 10])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  have bit_11 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 11])) = BitVec.ofBool false := by
    rw [singletonAccess _ _ (by decide), bitOfMask (encode_mask x) (by decide)]
    rfl
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_5_27, slice_6_3, slice_8_24, slice_10_22, slice_11_13, slice_11_21, slice_12_4, slice_12_20, slice_19_13, slice_20_12, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_0_6_31, reject_0_8_95, reject_0_8_159, reject_0_8_191, reject_0_8_223, reject_0_10_575, reject_0_10_1023, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d503307f, reject_word_d50330ff, reject_word_d69f03e0, reject_word_d6bf03e0, bit_8, bit_9, bit_10, bit_11, field_rd,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem fullBody_reads (bti : Bool) (x : Fields) :
    (fullBody bti x).Reads TimedWaitBody.reads := by
  have btiRead : ∀ l ∈ BtiStep.btiReads, l ∈ TimedWaitBody.reads := by
    intro l h
    exact List.mem_append_left _ (List.mem_append_right _ h)
  exact .test (fun _ _ agree => FeatureGate.feature_agree .FEAT_WFxT agree (by decide))
    (EodCases.eodW_reads btiRead _ (TimedWaitBody.prog_reads _ _))
    (EodCases.eodW_reads btiRead _ (.raise (fun _ _ _ => rfl)))

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let pre : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
  change decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit x.rd pre = (fullBody bti x).run pre
  cases hf : featureAt pre.regs .FEAT_WFxT
  · simp only [decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_false,
      ↓reduceIte, fullBody, Prog.run_test, Bool.false_eq_true]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedExit pre
      hb ready.aarch64 ready.aa64el0 rfl
  · simp only [decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit, HaveFeatWFxT, feature_run, hf, bind, EStateM.bind, Bool.not_true,
      ↓reduceIte, fullBody, Prog.run_test, Sail.Int.toNatChecked]
    exact EodCases.eod_bind bti (execute_aarch64_instrs_system_sysinstwithreg_wfit x.rd.toNat) (TimedWaitBody.prog true x.rd) pre
      hb ready.aarch64 ready.aa64el0 (TimedWaitBody.prog_run true x.rd pre).symm

noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] TimedWaitBody.reads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .timedWait]
  calls_ok := by effects_cases
  choices := [514]
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def fullWitness : FormWitness form := ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec

end Wfit

end IsaWitness.Std.Forms.System
