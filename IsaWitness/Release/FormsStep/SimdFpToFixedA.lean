/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedA`:
    `FormData.Step` for 8 SimdFpToFixedA forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedA
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_FcvtasHalfScalar : Forms.ScalarFP.FcvtasHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtasHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtasHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtasHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtasHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtasHalfScalar real _ pc
      (Forms.ScalarFP.FcvtasHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtasHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtasHalfScalar.tail, Forms.ScalarFP.FcvtasHalfScalar.valid,
      Forms.ScalarFP.FcvtasHalfScalar.dst, Forms.ScalarFP.FcvtasHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtasFullScalar : Forms.ScalarFP.FcvtasFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtasFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtasFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtasFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtasFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtasFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtasFullScalar real _ pc
      (Forms.ScalarFP.FcvtasFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtasFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtasFullScalar.tail, Forms.ScalarFP.FcvtasFullScalar.valid,
      Forms.ScalarFP.FcvtasFullScalar.dst, Forms.ScalarFP.FcvtasFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtasHalfVector : Forms.ScalarFP.FcvtasHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtasHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtasHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtasHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtasHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtasHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtasHalfVector real _ pc
      (Forms.ScalarFP.FcvtasHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtasHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtasHalfVector.tail, Forms.ScalarFP.FcvtasHalfVector.valid,
      Forms.ScalarFP.FcvtasHalfVector.dst, Forms.ScalarFP.FcvtasHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtasFullVector : Forms.ScalarFP.FcvtasFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtasFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtasFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtasFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtasFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtasFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtasFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtasFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtasFullVector real _ pc
      (Forms.ScalarFP.FcvtasFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtasFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtasFullVector.tail, Forms.ScalarFP.FcvtasFullVector.valid,
      Forms.ScalarFP.FcvtasFullVector.dst, Forms.ScalarFP.FcvtasFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtauHalfScalar : Forms.ScalarFP.FcvtauHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtauHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtauHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtauHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtauHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtauHalfScalar real _ pc
      (Forms.ScalarFP.FcvtauHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtauHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtauHalfScalar.tail, Forms.ScalarFP.FcvtauHalfScalar.valid,
      Forms.ScalarFP.FcvtauHalfScalar.dst, Forms.ScalarFP.FcvtauHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtauFullScalar : Forms.ScalarFP.FcvtauFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtauFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtauFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtauFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtauFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtauFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtauFullScalar real _ pc
      (Forms.ScalarFP.FcvtauFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtauFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtauFullScalar.tail, Forms.ScalarFP.FcvtauFullScalar.valid,
      Forms.ScalarFP.FcvtauFullScalar.dst, Forms.ScalarFP.FcvtauFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtauHalfVector : Forms.ScalarFP.FcvtauHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtauHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtauHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtauHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtauHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtauHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtauHalfVector real _ pc
      (Forms.ScalarFP.FcvtauHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtauHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtauHalfVector.tail, Forms.ScalarFP.FcvtauHalfVector.valid,
      Forms.ScalarFP.FcvtauHalfVector.dst, Forms.ScalarFP.FcvtauHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtauFullVector : Forms.ScalarFP.FcvtauFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtauFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtauFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtauFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtauFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtauFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtauFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtauFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpToFixedA.step_fcvtauFullVector real _ pc
      (Forms.ScalarFP.FcvtauFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtauFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtauFullVector.tail, Forms.ScalarFP.FcvtauFullVector.valid,
      Forms.ScalarFP.FcvtauFullVector.dst, Forms.ScalarFP.FcvtauFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.program,
      FpSimdToFixedValue.program,
      SimdFpToFixedA.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))


end IsaWitness.Release.FormsStep.SimdFpToFixedA
