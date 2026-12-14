/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedScaled`:
    `FormData.Step` for 4 SimdFp ScaledToFixed forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedScaled
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_SimdScaledToFixed_FcvtzsScalar :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data rfl x
  have h_immh : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpScaledToFixed.step_fcvtzs_fix_sisd real _ pc
      (Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.encode x)
      x.immh x.immb x.rn x.rd s ready hb hmask h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [
      Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.body,
      Case.ofLawful, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.dst,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.src]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    unfold Forms.Impl.BtiStep.bumps; dsimp only [List.foldr]
    exact simdScaled_converted_eq real _ _ _ _ _ _ _ _)

public theorem step_SimdScaledToFixed_FcvtzsVector :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immh : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpScaledToFixed.step_fcvtzs_fix_simd real _ pc
      (Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.encode x)
      x.q x.immh x.immb x.rn x.rd s ready hb hmask h_q h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [
      Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.body,
      Case.ofLawful, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.dst,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.src]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    unfold Forms.Impl.BtiStep.bumps; dsimp only [List.foldr]
    exact simdScaled_converted_eq real _ _ _ _ _ _ _ _)

public theorem step_SimdScaledToFixed_FcvtzuScalar :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data rfl x
  have h_immh : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpScaledToFixed.step_fcvtzu_fix_sisd real _ pc
      (Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.encode x)
      x.immh x.immb x.rn x.rd s ready hb hmask h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [
      Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.body,
      Case.ofLawful, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.dst,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.src]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    unfold Forms.Impl.BtiStep.bumps; dsimp only [List.foldr]
    exact simdScaled_converted_eq real _ _ _ _ _ _ _ _)

public theorem step_SimdScaledToFixed_FcvtzuVector :
    Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immh : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [
      fld_eq_extractLsb', Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpScaledToFixed.step_fcvtzu_fix_simd real _ pc
      (Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.encode x)
      x.q x.immh x.immb x.rn x.rd s ready hb hmask h_q h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [
      Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body,
      Case.ofLawful, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.dst,
      Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.src]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    unfold Forms.Impl.BtiStep.bumps; dsimp only [List.foldr]
    exact simdScaled_converted_eq real _ _ _ _ _ _ _ _)


end IsaWitness.Release.FormsStep.SimdFpToFixedScaled
