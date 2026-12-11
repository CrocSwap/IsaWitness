/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.System.PacAddHint
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.PaciaHint.Defs
import all IsaWitness.Std.Forms.System.PaciaHint.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.LdstKit
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.System.PaciaHint
open IsaWitness.Std.Decode
open IsaWitness.Std.Forms.System.PacAddHint

private theorem field_link (x : Fields) :
    (encode x).extractLsb' 9 1 = x.link := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_second (x : Fields) :
    (encode x).extractLsb' 5 1 = x.second := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xfffffddf#32 = 0xd503211f#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_link := field_link x
  rw [h, field_link] at h_link
  have h_second := field_second x
  rw [h, field_second] at h_second
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 9 1, word.extractLsb' 5 1⟩, ?_⟩
  replace h : word &&& 0xfffffddf#32 = 0xd503211f#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

private theorem binding (x : Fields) :
    RangedBinding (encode x) 104 712 (decode_pacia_aarch64_instrs_integer_pac_pacia_hint (0#2 +++ x.second) (0#2 +++ x.link +++ 1#1)) := by
  constructor
  intro real _ pc s skipEarlier ready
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
  have slice_4_1 : (encode x).extractLsb' 4 1 = 1#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_6_3 : (encode x).extractLsb' 6 3 = 4#3 := by
    exact sliceOfMask (lo := 6) (len := 3) (encode_mask x) (by decide)
  have slice_10_22 : (encode x).extractLsb' 10 22 = 3489992#22 := by
    exact sliceOfMask (lo := 10) (len := 22) (encode_mask x) (by decide)
  have slice_11_13 : (encode x).extractLsb' 11 13 = 100#13 := by
    exact sliceOfMask (lo := 11) (len := 13) (encode_mask x) (by decide)
  have slice_11_21 : (encode x).extractLsb' 11 21 = 1744996#21 := by
    exact sliceOfMask (lo := 11) (len := 21) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 2#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872498#20 := by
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
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 7) (191#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_8_223 : ((encode x).extractLsb' 0 8 == 223#8) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 7) (bit := 6) (223#8)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_575 : ((encode x).extractLsb' 0 10 == 575#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 8) (575#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_0_10_1023 : ((encode x).extractLsb' 0 10 == 1023#10) = false := by
    exact rejectMaskedSlice (lo := 0) (hi := 9) (bit := 6) (1023#10)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_8_24_13959972 : ((encode x).extractLsb' 8 24 == 13959972#24) = false := by
    exact rejectMaskedSlice (lo := 8) (hi := 31) (bit := 8) (13959972#24)
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)
  have reject_word_d500401f : (encode x == 0xd500401f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d500405f : (encode x == 0xd500405f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503201f : (encode x == 0xd503201f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503203f : (encode x == 0xd503203f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320df : (encode x == 0xd50320df#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503221f : (encode x == 0xd503221f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503223f : (encode x == 0xd503223f#32) = false := by
    apply rejectWord _ _ 8
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 6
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
    apply rejectWord _ _ 10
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
  have bit_8 :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (encode x) 8])) = BitVec.ofBool true := by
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
  have packed_5_3 : (encode x).extractLsb' 5 3 = 0#2 +++ x.second := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have packed_8_4 : (encode x).extractLsb' 8 4 = 0#2 +++ x.link +++ 1#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_4_1, slice_6_3, slice_10_22, slice_11_13, slice_11_21, slice_12_4, slice_12_20, slice_19_13, slice_20_12, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_0_8_95, reject_0_8_159, reject_0_8_191, reject_0_8_223, reject_0_10_575, reject_0_10_1023, reject_8_24_13959972, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d69f03e0, reject_word_d6bf03e0, bit_8, bit_10, bit_11, packed_5_3, packed_8_4, field_link, field_second,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready, skipEarlier]
  all_goals rfl

def program (bti : Bool) (x : Fields) : Prog :=
  PacAddHint.program IntegerPac.Pacia.operation bti (PacHint.select x.link x.second)

private theorem decode_eq : EodCases.DecodeEq form encode program [] := by
  intro bti real _ x pc s ready hb
  have skipped : (Register.SEE.get s.regs <b 104) = false :=
    decide_eq_false (Int.not_lt.mpr (ready.seeGe 104 rfl))
  rw [(binding x).dispatch real pc s skipped (BtiStep.ready_see form s ready)]
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs]
  let t : State := { s with regs := Register.SEE.set 712 s.regs }
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready 712 []
  change decode_pacia_aarch64_instrs_integer_pac_pacia_hint (0#2 +++ x.second) (0#2 +++ x.link +++ 1#1) t = (program bti x).run t
  have hb' : featureAt t.regs .FEAT_BTI = bti := hb
  rcases x with ⟨link, second⟩
  rcases AddSubImm.bit1_cases link with rfl | rfl
  all_goals rcases AddSubImm.bit1_cases second with rfl | rfl
  · exact hint_run true bti .reg t cfg hb' _ (by cases bti <;> rfl)
  · rfl
  · exact hint_run true bti .zero t cfg hb' _ (by cases bti <;> rfl)
  · apply hint_run true bti .sp t cfg hb'
    have word : BitVec.setWidth 7 ((0#2 +++ 1#1 +++ 1#1) +++ (0#2 +++ 1#1)) = 25#7 := rfl
    cases bti <;>
      simp only [decode_pacia_aarch64_instrs_integer_pac_pacia_hint, word, HaveBTIExt, EStateM.bind, Bind.bind, bind,
        feature_run, hb', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, PacHint.stack,
        pure, EStateM.pure]
    all_goals first | rfl | cases BTypeCompatible_PACIXSP () t <;> rfl

noncomputable def spec : FormSpec form where
  Fields := Fields
  encode := encode
  encode_mask := encode_mask
  encode_inj := encode_inj
  encode_onto word h _ := encode_onto word h
  cases := EodCases.cases program form.seeIndex []
  sat := rangedSat form (by decide) rfl program
  covers := EodCases.covers form program form.seeIndex []
  reads := ldstReads
  reads_ok := EodCases.reads_ok program form.seeIndex [] ldstReads
    (fun bti x => program_reads _ bti (PacHint.select x.link x.second))

theorem step : StepTheorem spec := EodCases.step decode_eq

theorem case_effects (c : Case Fields) (hc : c ∈ spec.cases) (real : Type) [SailReal real] (x : Fields) :
    ScalarFP.ProgramEffects (.field .BTypeCompatible :: PacHint.writes) PacHint.calls [] (c.prog real x) :=
  casesEffects (p := program) (fun bti x => program_effects _ bti (PacHint.select x.link x.second)) c hc real x

noncomputable def effects : FormEffects spec where
  writes := .field .BTypeCompatible :: PacHint.writes
  writes_ok c hc real _ x := (case_effects c hc real x).writes
  calls := PacHint.calls
  calls_ok c hc real _ x := (case_effects c hc real x).calls
  choices := []
  choices_ok c hc real _ x := (case_effects c hc real x).choices
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec
end IsaWitness.Std.Forms.System.PaciaHint
end
