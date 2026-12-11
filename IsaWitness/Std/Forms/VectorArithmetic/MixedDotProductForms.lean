/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.SimdSegments
public import IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.VectorArithmetic.MixedDotProductForms.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MixedDotProductForms.Defs

@[expose] public section

/-! Exact AdvSIMD mixed-sign byte dot product forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic

namespace SudotElement

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_l (x : Fields) :
    (encode x).extractLsb' 21 1 = x.l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_m (x : Fields) :
    (encode x).extractLsb' 20 1 = x.m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 4 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_h (x : Fields) :
    (encode x).extractLsb' 11 1 = x.h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xbfc0f400#32 = 0xf00f000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_l := field_l x
  rw [h, field_l] at h_l
  have h_m := field_m x
  rw [h, field_m] at h_m
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_h := field_h x
  rw [h, field_h] at h_h
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 21 1, word.extractLsb' 20 1, word.extractLsb' 16 4, word.extractLsb' 11 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfc0f400#32 = 0xf00f000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 993 (decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp x.rd x.rn x.h x.rm x.m x.l 0#1 x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFC0F400#32 = 0x0F00F000#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 14 < segments.length := by
    change 14 < 16
    decide
  let arm := List.get segments[14] ⟨19, by change 19 < 36; decide⟩
  have winner : segments[14].find? (fun entry => entry.route.see == 993) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 14 0xBFC0F400#32 0x0F00F000#32 none 993 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 14 segmentIndex none 993 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have fixed23 : (encode x).extractLsb' 23 1 = 0#1 :=
    sliceOfMask (lo := 23) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1) (Sail.BitVec.slice (encode x) 16 4) (Sail.BitVec.slice (encode x) 20 1) (Sail.BitVec.slice (encode x) 21 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 993 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_h, field_rm, field_m, field_l, fixed23, field_q]

def ungatedExec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := wide) (fun x => some (.byte (wide x))) dst
    (fun x _ => dataSize (wide x)) (fun x _ => [(source x).site])
    (fun x _ => MixedDotProduct.value (source x) (wide x) (dst x) (lhs x) (rhs x))
    (fun x _ => MixedDotProduct.value_reads (source x) (wide x) (dst x) (lhs x) (rhs x))

def exec : BtiStep.ExecSpec Fields := FeatureProgram.wrap .FEAT_I8MM ungatedExec

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s cfg
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [model, FeatureProgram.body, FeatureGate.guard, exec, FeatureProgram.wrap,
      Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact VectorResult.result_run (dataSize_legal (wide x))
      (MixedDotProduct.model_run (source x) (wide x) (dst x) (lhs x) (rhs x)) s cfg

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 993 s.regs }
  change decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp x.rd x.rn x.h x.rm x.m x.l 0#1 x.q t = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) t
  rw [model, FeatureProgram.body, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, l, m, rm, h, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    cases hf : featureAt t.regs .FEAT_I8MM <;>
    simp (config := {decide := true}) only [decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, HaveInt8MatMulExt, feature_run, hf,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      ungatedModel, MixedDotProduct.model, source, dst, lhs, rhs, wide, dataSize, DotProduct.lanes,
      BitVec.reduceBEq, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by simd_effects_cases
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by simd_effects_cases
  choices := [514, 721, 137, 6]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end SudotElement

namespace UsdotElement

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_l (x : Fields) :
    (encode x).extractLsb' 21 1 = x.l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_m (x : Fields) :
    (encode x).extractLsb' 20 1 = x.m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 4 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_h (x : Fields) :
    (encode x).extractLsb' 11 1 = x.h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xbfc0f400#32 = 0xf80f000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_l := field_l x
  rw [h, field_l] at h_l
  have h_m := field_m x
  rw [h, field_m] at h_m
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_h := field_h x
  rw [h, field_h] at h_h
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 21 1, word.extractLsb' 20 1, word.extractLsb' 16 4, word.extractLsb' 11 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfc0f400#32 = 0xf80f000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 994 (decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp x.rd x.rn x.h x.rm x.m x.l 1#1 x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFC0F400#32 = 0x0F80F000#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 14 < segments.length := by
    change 14 < 16
    decide
  let arm := List.get segments[14] ⟨20, by change 20 < 36; decide⟩
  have winner : segments[14].find? (fun entry => entry.route.see == 994) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 14 0xBFC0F400#32 0x0F80F000#32 none 994 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 14 segmentIndex none 994 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have fixed23 : (encode x).extractLsb' 23 1 = 1#1 :=
    sliceOfMask (lo := 23) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1) (Sail.BitVec.slice (encode x) 16 4) (Sail.BitVec.slice (encode x) 20 1) (Sail.BitVec.slice (encode x) 21 1) (Sail.BitVec.slice (encode x) 23 1) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 994 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_h, field_rm, field_m, field_l, fixed23, field_q]

def ungatedExec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := wide) (fun x => some (.byte (wide x))) dst
    (fun x _ => dataSize (wide x)) (fun x _ => [(source x).site])
    (fun x _ => MixedDotProduct.value (source x) (wide x) (dst x) (lhs x) (rhs x))
    (fun x _ => MixedDotProduct.value_reads (source x) (wide x) (dst x) (lhs x) (rhs x))

def exec : BtiStep.ExecSpec Fields := FeatureProgram.wrap .FEAT_I8MM ungatedExec

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s cfg
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [model, FeatureProgram.body, FeatureGate.guard, exec, FeatureProgram.wrap,
      Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact VectorResult.result_run (dataSize_legal (wide x))
      (MixedDotProduct.model_run (source x) (wide x) (dst x) (lhs x) (rhs x)) s cfg

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 994 s.regs }
  change decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp x.rd x.rn x.h x.rm x.m x.l 1#1 x.q t = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) t
  rw [model, FeatureProgram.body, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, l, m, rm, h, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    cases hf : featureAt t.regs .FEAT_I8MM <;>
    simp (config := {decide := true}) only [decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, HaveInt8MatMulExt, feature_run, hf,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      ungatedModel, MixedDotProduct.model, source, dst, lhs, rhs, wide, dataSize, DotProduct.lanes,
      BitVec.reduceBEq, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by simd_effects_cases
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by simd_effects_cases
  choices := [514, 721, 137, 6]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end UsdotElement

namespace UsdotVector

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xbfe0fc00#32 = 0xe809c00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 16 5, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfe0fc00#32 = 0xe809c00#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 1025 (decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot x.rd x.rn x.rm x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE0FC00#32 = 0x0E809C00#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 14 < segments.length := by
    change 14 < 16
    decide
  let arm := List.get segments[14] ⟨32, by change 32 < 36; decide⟩
  have winner : segments[14].find? (fun entry => entry.route.see == 1025) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 14 0xBFE0FC00#32 0x0E809C00#32 none 1025 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 14 segmentIndex none 1025 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 1025 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_rm, field_q]

def ungatedExec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := wide) (fun x => some (.byte (wide x))) dst
    (fun x _ => dataSize (wide x)) (fun x _ => [(source x).site])
    (fun x _ => MixedDotProduct.value (source x) (wide x) (dst x) (lhs x) (rhs x))
    (fun x _ => MixedDotProduct.value_reads (source x) (wide x) (dst x) (lhs x) (rhs x))

def exec : BtiStep.ExecSpec Fields := FeatureProgram.wrap .FEAT_I8MM ungatedExec

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s cfg
  cases hf : featureAt s.regs .FEAT_I8MM <;>
    simp only [model, FeatureProgram.body, FeatureGate.guard, exec, FeatureProgram.wrap,
      Prog.run_test, hf, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact VectorResult.result_run (dataSize_legal (wide x))
      (MixedDotProduct.model_run (source x) (wide x) (dst x) (lhs x) (rhs x)) s cfg

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 1025 s.regs }
  change decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot x.rd x.rn x.rm x.q t = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) t
  rw [model, FeatureProgram.body, ← FeatureGate.move_after_end _ t _ _ ready.aarch64 ready.aa64el0]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, rm, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    cases hf : featureAt t.regs .FEAT_I8MM <;>
    simp (config := {decide := true}) only [decode_usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, HaveInt8MatMulExt, feature_run, hf,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat,
      ungatedModel, MixedDotProduct.model, source, dst, lhs, rhs, wide, dataSize, DotProduct.lanes,
      BitVec.reduceBEq, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by simd_effects_cases
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by simd_effects_cases
  choices := [514, 721, 137, 6]
  choices_ok := by simd_effects_cases
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end UsdotVector

end IsaWitness.Std.Forms.VectorArithmetic
