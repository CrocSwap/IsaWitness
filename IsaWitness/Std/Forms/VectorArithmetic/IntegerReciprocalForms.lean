/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.SimdSegments
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
public import IsaWitness.Std.Kit.RealBtiStep
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalForms.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalForms.Defs

@[expose] public section

/-! Unsigned integer reciprocal and reciprocal square root estimate. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.SimdSegments
open IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic

namespace Urecpe

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_sz (x : Fields) :
    (encode x).extractLsb' 22 1 = x.sz := by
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
  show encode x &&& 0xbfbffc00#32 = 0xea1c800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_sz := field_sz x
  rw [h, field_sz] at h_sz
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 22 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfbffc00#32 = 0xea1c800#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : RealBinding (encode x) 1023 (fun real _ => decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int (real := real) x.rd x.rn x.sz x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFBFFC00#32 = 0x0EA1C800#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 14 < segments.length := by
    change 14 < 16
    decide
  let arm := List.get segments[14] ⟨30, by change 30 < 36; decide⟩
  have winner : segments[14].find? (fun entry => entry.route.see == 1023) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 14 0xBFBFFC00#32 0x0EA1C800#32 none 1023 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 14 segmentIndex none 1023 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int (real := real) (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 1023 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_sz, field_q]

def exec : RealBtiStep.ExecSpec Fields where
  prog _ _ x := if x.sz == 1#1 then .raise (fun _ => .Error_Undefined ())
    else IntegerReciprocalVector.program false (wide x) (dst x) (src x)
  reads := ScalarFP.reads
  prog_reads _ _ x := by
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact IntegerReciprocalVector.program_reads false (wide x) (dst x) (src x)
  bti_reads := ScalarFP.reads_bti

private theorem exec_eq : RealBtiStep.Ready.ExecEq model exec := by
  intro real _ x s cfg
  change model real x s = ((exec.prog real x)).run s
  cases h : (x.sz == 1#1) <;>
    simp only [model, exec, h, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · exact IntegerReciprocalVector.model_run (real := real) false (wide x) (dst x) (src x) s cfg
  · rfl

theorem decode_eq : RealBtiStep.Ready.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 1023 s.regs }
  change decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int (real := real) x.rd x.rn x.sz x.q t =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model real x) t
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, sz, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    rcases IsaWitness.Std.Regime.bit1_cases sz with rfl | rfl <;>
    simp (config := {decide := true}) only [decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, model, IntegerReciprocalVector.model,
      dst, src, wide, dataSize, DotProduct.lanes, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  RealBtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := RealBtiStep.Ready.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_writes _ _ _ _ _ (by simp [userLocs, List.mem_finRange])
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_calls _ _ _ _ _
  choices := [5024, 514, 721, 137, 6]
  choices_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_choices _ _ _ _ _ (by decide)
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end Urecpe

namespace Ursqrte

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_sz (x : Fields) :
    (encode x).extractLsb' 22 1 = x.sz := by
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
  show encode x &&& 0xbfbffc00#32 = 0x2ea1c800#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_sz := field_sz x
  rw [h, field_sz] at h_sz
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 22 1, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfbffc00#32 = 0x2ea1c800#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : RealBinding (encode x) 1024 (fun real _ => decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int (real := real) x.rd x.rn x.sz x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFBFFC00#32 = 0x2EA1C800#32 := encode_mask x
  let segments := blocks (real := real) pc (encode x)
  have segmentIndex : 14 < segments.length := by
    change 14 < 16
    decide
  let arm := List.get segments[14] ⟨31, by change 31 < 36; decide⟩
  have winner : segments[14].find? (fun entry => entry.route.see == 1024) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 14 0xBFBFFC00#32 0x2EA1C800#32 none 1024 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 14 segmentIndex none 1024 arm pinned
    (restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  rw [exactCall]
  change decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int (real := real) (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 1024 s.regs } = _
  simp only [Sail.BitVec.slice, field_rd, field_rn, field_sz, field_q]

def exec : RealBtiStep.ExecSpec Fields where
  prog _ _ x := if x.sz == 1#1 then .raise (fun _ => .Error_Undefined ())
    else IntegerReciprocalVector.program true (wide x) (dst x) (src x)
  reads := ScalarFP.reads
  prog_reads _ _ x := by
    split
    · exact .raise (fun _ _ _ => rfl)
    · exact IntegerReciprocalVector.program_reads true (wide x) (dst x) (src x)
  bti_reads := ScalarFP.reads_bti

private theorem exec_eq : RealBtiStep.Ready.ExecEq model exec := by
  intro real _ x s cfg
  change model real x s = ((exec.prog real x)).run s
  cases h : (x.sz == 1#1) <;>
    simp only [model, exec, h, Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · exact IntegerReciprocalVector.model_run (real := real) true (wide x) (dst x) (src x) s cfg
  · rfl

theorem decode_eq : RealBtiStep.Ready.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let t : State := { s with regs := Register.SEE.set 1024 s.regs }
  change decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int (real := real) x.rd x.rn x.sz x.q t =
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model real x) t
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  rcases x with ⟨q, sz, rn, rd⟩
  rcases IsaWitness.Std.Regime.bit1_cases q with rfl | rfl <;>
    rcases IsaWitness.Std.Regime.bit1_cases sz with rfl | rfl <;>
    simp (config := {decide := true}) only [decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, model, IntegerReciprocalVector.model,
      dst, src, wide, dataSize, DotProduct.lanes, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

noncomputable def spec : FormSpec form :=
  RealBtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := RealBtiStep.Ready.spec_step decode_eq exec_eq

noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [.bInt .SEE]
  writes_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_writes _ _ _ _ _ (by simp [userLocs, List.mem_finRange])
  calls := [.fpAccessTrap, .takeException, .branchTargetException]
  calls_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_calls _ _ _ _ _
  choices := [5026, 514, 721, 137, 6]
  choices_ok := by
    simd_effects_cases
    all_goals exact IntegerReciprocalVector.loop_choices _ _ _ _ _ (by decide)
  raises := true
  raises_ok impossible := Bool.noConfusion impossible

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

#isaw_lint spec

end Ursqrte

end IsaWitness.Std.Forms.VectorArithmetic
