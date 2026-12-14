/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedZ`:
    `FormData.Step` for 8 SimdFpToFixedZ forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedZ
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_FcvtzsHalfScalar : Forms.ScalarFP.FcvtzsHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzsHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzsHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtzsHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzsHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzsHalfScalar real _ pc (Forms.ScalarFP.FcvtzsHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzsHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzsHalfScalar.tail, Forms.ScalarFP.FcvtzsHalfScalar.valid,
      Forms.ScalarFP.FcvtzsHalfScalar.dst, Forms.ScalarFP.FcvtzsHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtzsFullScalar : Forms.ScalarFP.FcvtzsFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzsFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzsFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtzsFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzsFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzsFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzsFullScalar real _ pc (Forms.ScalarFP.FcvtzsFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzsFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzsFullScalar.tail, Forms.ScalarFP.FcvtzsFullScalar.valid,
      Forms.ScalarFP.FcvtzsFullScalar.dst, Forms.ScalarFP.FcvtzsFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtzsHalfVector : Forms.ScalarFP.FcvtzsHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzsHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzsHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtzsHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzsHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzsHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzsHalfVector real _ pc (Forms.ScalarFP.FcvtzsHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzsHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzsHalfVector.tail, Forms.ScalarFP.FcvtzsHalfVector.valid,
      Forms.ScalarFP.FcvtzsHalfVector.dst, Forms.ScalarFP.FcvtzsHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtzsFullVector : Forms.ScalarFP.FcvtzsFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzsFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzsFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtzsFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtzsFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzsFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzsFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzsFullVector real _ pc (Forms.ScalarFP.FcvtzsFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzsFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzsFullVector.tail, Forms.ScalarFP.FcvtzsFullVector.valid,
      Forms.ScalarFP.FcvtzsFullVector.dst, Forms.ScalarFP.FcvtzsFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtzuHalfScalar : Forms.ScalarFP.FcvtzuHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzuHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzuHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtzuHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzuHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzuHalfScalar real _ pc (Forms.ScalarFP.FcvtzuHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzuHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzuHalfScalar.tail, Forms.ScalarFP.FcvtzuHalfScalar.valid,
      Forms.ScalarFP.FcvtzuHalfScalar.dst, Forms.ScalarFP.FcvtzuHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtzuFullScalar : Forms.ScalarFP.FcvtzuFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzuFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzuFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtzuFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzuFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzuFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzuFullScalar real _ pc (Forms.ScalarFP.FcvtzuFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzuFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzuFullScalar.tail, Forms.ScalarFP.FcvtzuFullScalar.valid,
      Forms.ScalarFP.FcvtzuFullScalar.dst, Forms.ScalarFP.FcvtzuFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtzuHalfVector : Forms.ScalarFP.FcvtzuHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzuHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzuHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtzuHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzuHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzuHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzuHalfVector real _ pc (Forms.ScalarFP.FcvtzuHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzuHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzuHalfVector.tail, Forms.ScalarFP.FcvtzuHalfVector.valid,
      Forms.ScalarFP.FcvtzuHalfVector.dst, Forms.ScalarFP.FcvtzuHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtzuFullVector : Forms.ScalarFP.FcvtzuFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtzuFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtzuFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtzuFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtzuFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtzuFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtzuFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtzuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkZ.step_fcvtzuFullVector real _ pc (Forms.ScalarFP.FcvtzuFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtzuFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtzuFullVector.tail, Forms.ScalarFP.FcvtzuFullVector.valid,
      Forms.ScalarFP.FcvtzuFullVector.dst, Forms.ScalarFP.FcvtzuFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkZ.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))


end IsaWitness.Release.FormsStep.SimdFpToFixedZ
