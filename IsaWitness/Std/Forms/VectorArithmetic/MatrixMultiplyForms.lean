/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.SimdSegments
public import IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyAccumulate
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyForms.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyForms.Defs

@[expose] public section

/-! Exact AdvSIMD integer matrix multiply-accumulate forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic

namespace Smmla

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
  show encode x &&& 0xffe0fc00#32 = 0x4e80a400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 5, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xffe0fc00#32 = 0x4e80a400#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 857 (decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 0#1) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x4E80A400#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 11 < segments.length := by
    change 11 < 16
    decide
  let arm := List.get segments[11] ⟨12, by change 12 < 34; decide⟩
  have winner : segments[11].find? (fun entry => entry.route.see == 857) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 11 0xFFE0FC00#32 0x4E80A400#32 none 857 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 11 segmentIndex none 857 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have fixed11 : (encode x).extractLsb' 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) pinned (by decide)
  have fixed29 : (encode x).extractLsb' 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 29 1) { s with regs := Register.SEE.set 857 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, fixed11, field_rm, fixed29]

def exec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := fun _ => true) (fun _ => some (.byte true)) dst
    (fun _ _ => 128) (fun _ _ => MatrixMultiplyAccumulate.sites)
    (fun x _ => MatrixMultiplyAccumulate.value false false (dst x) (rhs x) (lhs x))
    (fun x _ => MatrixMultiplyAccumulate.value_reads false false (dst x) (rhs x) (lhs x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  exact VectorResult.result_run (dataSize_legal true)
    (MatrixMultiplyAccumulate.model_run false false (dst x) (rhs x) (lhs x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_I8MM)
    (BtiStep.bumps decodeDraws (EodCases.eodW bti (exec.prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads (.field .FeatureImpl :: exec.reads) := by
  apply Prog.Reads.test (fun _ _ h => FeatureGate.feature_agree .FEAT_I8MM h (List.Mem.head _))
  · exact FeatureProgram.reads_cons _
      (BtiStep.bumps_reads _ _ (EodCases.eodW_reads exec.bti_reads bti (exec.prog_reads x)))
  · exact FeatureProgram.reads_cons _
      (EodCases.eodW_reads exec.bti_reads bti (.raise (fun _ _ _ => rfl)))

private theorem decodeFields (x : Fields) (s : State) (present : Bool)
    (feature : featureAt s.regs .FEAT_I8MM = present) :
    decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 0#1 s =
      if present then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState decodeDraws s)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases present <;>
    simp (config := {decide := true}) only [decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, HaveInt8MatMulExt, feature_run, feature,
      model, MatrixMultiplyAccumulate.model, dst, lhs, rhs, decodeDraws, nat, bind, EStateM.bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure, EStateM.pure, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 857 s.regs }
  change decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 0#1 t = (body bti x).run t
  have hbT : featureAt t.regs .FEAT_BTI = bti := hb
  cases hf : featureAt t.regs .FEAT_I8MM
  · rw [decodeFields x t false hf]
    simp only [Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, hf]
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready 857 []
    exact EodCases.eod_bind bti _ _ t hbT cfg.aarch64 cfg.aa64el0 rfl
  · rw [decodeFields x t true hf]
    simp only [↓reduceIte, body, Prog.run_test, hf, BtiStep.run_bumps]
    let v := BtiStep.bumpsState decodeDraws t
    have cfg : ReadyBtiStep.ExecutionConfig v.regs := ReadyBtiStep.preparedConfig ready 857 decodeDraws
    have hbV : featureAt v.regs .FEAT_BTI = bti := by
      change featureAt (BtiStep.bumpsState decodeDraws t).regs .FEAT_BTI = bti
      rw [BtiStep.bumpsState_regs]
      exact hbT
    exact EodCases.eod_bind bti _ _ v hbV cfg.aarch64 cfg.aa64el0 (exec_eq x v cfg)

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] (.field .FeatureImpl :: exec.reads) body_reads
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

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

end Smmla

namespace Ummla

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
  show encode x &&& 0xffe0fc00#32 = 0x6e80a400#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 5, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xffe0fc00#32 = 0x6e80a400#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 858 (decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 1#1) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x6E80A400#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 11 < segments.length := by
    change 11 < 16
    decide
  let arm := List.get segments[11] ⟨13, by change 13 < 34; decide⟩
  have winner : segments[11].find? (fun entry => entry.route.see == 858) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 11 0xFFE0FC00#32 0x6E80A400#32 none 858 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 11 segmentIndex none 858 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have fixed11 : (encode x).extractLsb' 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) pinned (by decide)
  have fixed29 : (encode x).extractLsb' 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 29 1) { s with regs := Register.SEE.set 858 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, fixed11, field_rm, fixed29]

def exec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := fun _ => true) (fun _ => some (.byte true)) dst
    (fun _ _ => 128) (fun _ _ => MatrixMultiplyAccumulate.sites)
    (fun x _ => MatrixMultiplyAccumulate.value true true (dst x) (rhs x) (lhs x))
    (fun x _ => MatrixMultiplyAccumulate.value_reads true true (dst x) (rhs x) (lhs x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  exact VectorResult.result_run (dataSize_legal true)
    (MatrixMultiplyAccumulate.model_run true true (dst x) (rhs x) (lhs x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_I8MM)
    (BtiStep.bumps decodeDraws (EodCases.eodW bti (exec.prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads (.field .FeatureImpl :: exec.reads) := by
  apply Prog.Reads.test (fun _ _ h => FeatureGate.feature_agree .FEAT_I8MM h (List.Mem.head _))
  · exact FeatureProgram.reads_cons _
      (BtiStep.bumps_reads _ _ (EodCases.eodW_reads exec.bti_reads bti (exec.prog_reads x)))
  · exact FeatureProgram.reads_cons _
      (EodCases.eodW_reads exec.bti_reads bti (.raise (fun _ _ _ => rfl)))

private theorem decodeFields (x : Fields) (s : State) (present : Bool)
    (feature : featureAt s.regs .FEAT_I8MM = present) :
    decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 1#1 s =
      if present then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState decodeDraws s)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases present <;>
    simp (config := {decide := true}) only [decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, HaveInt8MatMulExt, feature_run, feature,
      model, MatrixMultiplyAccumulate.model, dst, lhs, rhs, decodeDraws, nat, bind, EStateM.bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure, EStateM.pure, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 858 s.regs }
  change decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 0#1 x.rm 1#1 t = (body bti x).run t
  have hbT : featureAt t.regs .FEAT_BTI = bti := hb
  cases hf : featureAt t.regs .FEAT_I8MM
  · rw [decodeFields x t false hf]
    simp only [Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, hf]
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready 858 []
    exact EodCases.eod_bind bti _ _ t hbT cfg.aarch64 cfg.aa64el0 rfl
  · rw [decodeFields x t true hf]
    simp only [↓reduceIte, body, Prog.run_test, hf, BtiStep.run_bumps]
    let v := BtiStep.bumpsState decodeDraws t
    have cfg : ReadyBtiStep.ExecutionConfig v.regs := ReadyBtiStep.preparedConfig ready 858 decodeDraws
    have hbV : featureAt v.regs .FEAT_BTI = bti := by
      change featureAt (BtiStep.bumpsState decodeDraws t).regs .FEAT_BTI = bti
      rw [BtiStep.bumpsState_regs]
      exact hbT
    exact EodCases.eod_bind bti _ _ v hbV cfg.aarch64 cfg.aa64el0 (exec_eq x v cfg)

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] (.field .FeatureImpl :: exec.reads) body_reads
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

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

end Ummla

namespace Usmmla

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
  show encode x &&& 0xffe0fc00#32 = 0x4e80ac00#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 5, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xffe0fc00#32 = 0x4e80ac00#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 859 (decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 1#1 x.rm 0#1) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xFFE0FC00#32 = 0x4E80AC00#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 11 < segments.length := by
    change 11 < 16
    decide
  let arm := List.get segments[11] ⟨14, by change 14 < 34; decide⟩
  have winner : segments[11].find? (fun entry => entry.route.see == 859) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 11 0xFFE0FC00#32 0x4E80AC00#32 none 859 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 11 segmentIndex none 859 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have fixed11 : (encode x).extractLsb' 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) pinned (by decide)
  have fixed29 : (encode x).extractLsb' 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 11 1) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 29 1) { s with regs := Register.SEE.set 859 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, fixed11, field_rm, fixed29]

def exec : BtiStep.ExecSpec Fields :=
  PairSpec.exec (wide := fun _ => true) (fun _ => some (.byte true)) dst
    (fun _ _ => 128) (fun _ _ => MatrixMultiplyAccumulate.sites)
    (fun x _ => MatrixMultiplyAccumulate.value true false (dst x) (rhs x) (lhs x))
    (fun x _ => MatrixMultiplyAccumulate.value_reads true false (dst x) (rhs x) (lhs x))

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  exact VectorResult.result_run (dataSize_legal true)
    (MatrixMultiplyAccumulate.model_run true false (dst x) (rhs x) (lhs x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_I8MM)
    (BtiStep.bumps decodeDraws (EodCases.eodW bti (exec.prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

theorem body_reads (bti : Bool) (x : Fields) : (body bti x).Reads (.field .FeatureImpl :: exec.reads) := by
  apply Prog.Reads.test (fun _ _ h => FeatureGate.feature_agree .FEAT_I8MM h (List.Mem.head _))
  · exact FeatureProgram.reads_cons _
      (BtiStep.bumps_reads _ _ (EodCases.eodW_reads exec.bti_reads bti (exec.prog_reads x)))
  · exact FeatureProgram.reads_cons _
      (EodCases.eodW_reads exec.bti_reads bti (.raise (fun _ _ _ => rfl)))

private theorem decodeFields (x : Fields) (s : State) (present : Bool)
    (feature : featureAt s.regs .FEAT_I8MM = present) :
    decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 1#1 x.rm 0#1 s =
      if present then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState decodeDraws s)
      else EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  cases present <;>
    simp (config := {decide := true}) only [decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, HaveInt8MatMulExt, feature_run, feature,
      model, MatrixMultiplyAccumulate.model, dst, lhs, rhs, decodeDraws, nat, bind, EStateM.bind,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure, EStateM.pure, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl

theorem decode_eq : EodCases.DecodeEq form encode body [] := by
  intro bti real _ x pc s ready hb
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 859 s.regs }
  change decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla x.rd x.rn 1#1 x.rm 0#1 t = (body bti x).run t
  have hbT : featureAt t.regs .FEAT_BTI = bti := hb
  cases hf : featureAt t.regs .FEAT_I8MM
  · rw [decodeFields x t false hf]
    simp only [Bool.false_eq_true, ↓reduceIte, body, Prog.run_test, hf]
    have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready 859 []
    exact EodCases.eod_bind bti _ _ t hbT cfg.aarch64 cfg.aa64el0 rfl
  · rw [decodeFields x t true hf]
    simp only [↓reduceIte, body, Prog.run_test, hf, BtiStep.run_bumps]
    let v := BtiStep.bumpsState decodeDraws t
    have cfg : ReadyBtiStep.ExecutionConfig v.regs := ReadyBtiStep.preparedConfig ready 859 decodeDraws
    have hbV : featureAt v.regs .FEAT_BTI = bti := by
      change featureAt (BtiStep.bumpsState decodeDraws t).regs .FEAT_BTI = bti
      rw [BtiStep.bumpsState_regs]
      exact hbT
    exact EodCases.eod_bind bti _ _ v hbV cfg.aarch64 cfg.aa64el0 (exec_eq x v cfg)

noncomputable def spec : FormSpec form :=
  EodCases.spec body [] (.field .FeatureImpl :: exec.reads) body_reads
    encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := EodCases.spec_step decode_eq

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

end Usmmla

end IsaWitness.Std.Forms.VectorArithmetic
