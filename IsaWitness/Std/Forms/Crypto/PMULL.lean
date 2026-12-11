/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.PmullBinding
public import IsaWitness.Std.Forms.Crypto.PmullExec

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Crypto.PMULL
open Pmull

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def srcN (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def srcM (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩
def high (x : Fields) : Bool := x.high == 1#1
def width (x : Fields) : ElementWidth := if x.size == 0#2 then .byte else .doubleword

noncomputable def baseModel (x : Fields) : SailM Unit :=
  Pmull.model (width x) (high x) (dst x) (srcN x) (srcM x)

noncomputable def model (x : Fields) : SailM Unit :=
  if x.size == 0#2 then baseModel x
  else if x.size == 3#2 then FeatureProgram.body .FEAT_PMULL baseModel x
  else sailThrow (.Error_Undefined ())

def result (x : Fields) : Regs → BitVec 128 := value (width x) (high x) (srcN x) (srcM x)
theorem result_reads (x : Fields) : SimdAccess.ReadsRegs VectorResult.reads (result x) :=
  value_reads (width x) (high x) (srcN x) (srcM x)

def baseExec : BtiStep.ExecSpec Fields :=
  VectorResult.execSpec (fun _ => sites) dst result result_reads

def wideExec : BtiStep.ExecSpec Fields := FeatureProgram.wrap .FEAT_PMULL baseExec

def exec : BtiStep.ExecSpec Fields where
  prog x :=
    if x.size == 0#2 then baseExec.prog x
    else if x.size == 3#2 then wideExec.prog x
    else .raise (fun _ => .Error_Undefined ())
  reads := wideExec.reads
  bti_reads := wideExec.bti_reads
  prog_reads x := by
    split
    · exact FeatureProgram.reads_cons _ (baseExec.prog_reads x)
    split
    · exact wideExec.prog_reads x
    · exact .raise (fun _ _ _ => rfl)

private theorem exec_eq : ReadyBtiStep.ExecEq model exec := by
  intro x s ready
  have h : VectorResult.ResultEquation (baseModel x) sites (dst x) (result x) :=
    model_run (width x) (high x) (dst x) (srcN x) (srcM x)
  by_cases z : (x.size == 0#2) = true
  · simp only [model, exec, z, ↓reduceIte]
    exact VectorResult.result_run (by simp [SimdReg.Width]) h s ready
  · by_cases w : (x.size == 3#2) = true
    · simp only [model, exec, z, w, ↓reduceIte]
      exact VectorResult.featureExecEq .FEAT_PMULL (by simp [SimdReg.Width]) result_reads
        (fun f => model_run (width f) (high f) (dst f) (srcN f) (srcM f)) x s ready
    · simp only [model, exec, z, w, ↓reduceIte, Prog.run_raise]
      rfl

private theorem size_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have opts : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases opts with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))

private theorem high_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have opts : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases opts with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem decode_eq : RangedBtiStep.DecodeEq encode model form [] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s (BtiStep.ready_see form s ready)]
  let st := { s with regs := Register.SEE.set 715 s.regs }
  change decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
    x.rd x.rn x.rm x.size x.high st = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) st
  rcases size_cases x.size with z | r1 | r2 | w
  · rcases high_cases x.high with q | q <;>
      simp (config := {decide := true}) only [
        decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
        model, baseModel, width, high, Pmull.model, ElementWidth.bits, ElementWidth.lanes,
        Bool.toNat, z, q, BitVec.reduceBEq, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        bind, EStateM.bind, pure, EStateM.pure, dst, srcN, srcM, Sail.Int.toNatChecked,
        Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast] <;> rfl
  · simp (config := {decide := true}) [
      decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      model, r1, bind, EStateM.bind]
  · simp (config := {decide := true}) [
      decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      model, r2, bind, EStateM.bind]
  · simp only [model, w, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, FeatureProgram.body]
    rw [← FeatureGate.move_after_end _ st _ _ ready.aarch64 ready.aa64el0]
    rcases high_cases x.high with q | q <;>
      cases hf : featureAt st.regs .FEAT_PMULL <;>
      simp (config := {decide := true}) only [
        decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
        HaveBit128PMULLExt, feature_run, hf, baseModel, width, high, Pmull.model, ElementWidth.bits,
        ElementWidth.lanes, Bool.toNat, w, q, BitVec.reduceBEq, Bool.false_or,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind,
        pure, EStateM.pure, dst, srcN, srcM, Sail.Int.toNatChecked, Int.toNatChecked,
        Int.natCast_nonneg, Int.toNat_natCast] <;> rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode encode_mask encode_inj (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

#isaw_lint spec

end IsaWitness.Std.Forms.Crypto.PMULL
