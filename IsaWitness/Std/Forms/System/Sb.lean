/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.System.Core
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.System.Sb.Defs
import all IsaWitness.Std.Forms.System.Sb.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.System
namespace Sb

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  change 0xd50330ff#32 &&& 0xffffffff#32 = 0xd50330ff#32
  decide

theorem encode_inj : Function.Injective encode := fun _ _ _ => Subsingleton.elim _ _

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  change word &&& BitVec.allOnes 32 = 0xd50330ff#32 at h
  refine ⟨(), ?_⟩
  simpa only [encode, BitVec.and_allOnes] using h.symm

private theorem binding (x : Fields) :
    Binding (encode x) 768 (decode_sb_aarch64_instrs_system_barriers_sb 3#2 0#4) := by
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
  have slice_0_8 : (encode x).extractLsb' 0 8 = 255#8 := by
    exact sliceOfMask (lo := 0) (len := 8) (encode_mask x) (by decide)
  have slice_0_10 : (encode x).extractLsb' 0 10 = 255#10 := by
    exact sliceOfMask (lo := 0) (len := 10) (encode_mask x) (by decide)
  have slice_4_1 : (encode x).extractLsb' 4 1 = 1#1 := by
    exact sliceOfMask (lo := 4) (len := 1) (encode_mask x) (by decide)
  have slice_5_2 : (encode x).extractLsb' 5 2 = 3#2 := by
    exact sliceOfMask (lo := 5) (len := 2) (encode_mask x) (by decide)
  have slice_6_3 : (encode x).extractLsb' 6 3 = 3#3 := by
    exact sliceOfMask (lo := 6) (len := 3) (encode_mask x) (by decide)
  have slice_8_4 : (encode x).extractLsb' 8 4 = 0#4 := by
    exact sliceOfMask (lo := 8) (len := 4) (encode_mask x) (by decide)
  have slice_8_24 : (encode x).extractLsb' 8 24 = 13959984#24 := by
    exact sliceOfMask (lo := 8) (len := 24) (encode_mask x) (by decide)
  have slice_10_22 : (encode x).extractLsb' 10 22 = 3489996#22 := by
    exact sliceOfMask (lo := 10) (len := 22) (encode_mask x) (by decide)
  have slice_11_13 : (encode x).extractLsb' 11 13 = 102#13 := by
    exact sliceOfMask (lo := 11) (len := 13) (encode_mask x) (by decide)
  have slice_11_21 : (encode x).extractLsb' 11 21 = 1744998#21 := by
    exact sliceOfMask (lo := 11) (len := 21) (encode_mask x) (by decide)
  have slice_12_4 : (encode x).extractLsb' 12 4 = 3#4 := by
    exact sliceOfMask (lo := 12) (len := 4) (encode_mask x) (by decide)
  have slice_12_20 : (encode x).extractLsb' 12 20 = 872499#20 := by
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
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503205f : (encode x == 0xd503205f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503207f : (encode x == 0xd503207f#32) = false := by
    apply rejectWord _ _ 7
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503209f : (encode x == 0xd503209f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d50320bf : (encode x == 0xd50320bf#32) = false := by
    apply rejectWord _ _ 6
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
    apply rejectWord _ _ 6
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503225f : (encode x == 0xd503225f#32) = false := by
    apply rejectWord _ _ 5
    rw [bitOfMask (encode_mask x) (by decide)]
    decide
  have reject_word_d503227f : (encode x == 0xd503227f#32) = false := by
    apply rejectWord _ _ 7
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
  have reject_word_d69f03e0 : (encode x == 0xd69f03e0#32) = false := by
    apply rejectWord _ _ 0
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
  have matchWord : (encode x == 0xd50330ff#32) = true := by
    change (0xd50330ff#32 == 0xd50330ff#32) = true
    decide
  rw [ArmFull.Functions.__DecodeA64_BranchExcSys]
  simp (config := {decide := true}) only [
    Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd,
    slice_0_5, slice_0_6, slice_0_8, slice_0_10, slice_4_1, slice_5_2, slice_6_3, slice_8_4, slice_8_24, slice_10_22, slice_11_13, slice_11_21, slice_12_4, slice_12_20, slice_19_13, slice_20_12, slice_21_11, slice_24_7, slice_24_8, slice_25_7, slice_26_6, reject_word_d500401f, reject_word_d500405f, reject_word_d503201f, reject_word_d503203f, reject_word_d503205f, reject_word_d503207f, reject_word_d503209f, reject_word_d50320bf, reject_word_d50320df, reject_word_d503221f, reject_word_d503223f, reject_word_d503225f, reject_word_d503227f, reject_word_d503229f, reject_word_d50322df, reject_word_d503251f, reject_word_d69f03e0, reject_word_d6bf03e0, bit_8, bit_9, bit_10, bit_11, matchWord,
    Sail.BitVec.slice, BitVec.ofBool, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, pure, EStateM.pure, pure_bind,
    EStateM.bind, bind, PreSail.readReg_apply, PreSail.writeReg_apply, ready]
  all_goals rfl

private theorem exec_eq : BtiStep.ExecEq body exec := by
  apply FeatureProgram.exec_eq
  intro x s _
  rw [System.callBody_run]
  change execute_aarch64_instrs_system_barriers_sb x s = (Call.barrier (.Barrier_SB ())).run s
  cases x
  rfl

private theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let st : State := { s with regs := Register.SEE.set 768 s.regs }
  change decode_sb_aarch64_instrs_system_barriers_sb 3#2 0#4 st =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) st
  cases x
  unfold body FeatureProgram.body
  rw [← FeatureGate.move_after_end _ st _ _ ready.aarch64 ready.aa64el0]
  cases hb : featureAt st.regs .FEAT_SB <;>
    simp only [decode_sb_aarch64_instrs_system_barriers_sb, HaveSBExt, feature_run, bind, EStateM.bind, hb,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := FeatureGate.step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := [.bInt Bank_Int.SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .barrier]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Sb
end IsaWitness.Std.Forms.System
end
