/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedP`:
    `FormData.Step` for 8 SimdFpToFixedP forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedP
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_FcvtpsHalfScalar : Forms.ScalarFP.FcvtpsHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpsHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpsHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtpsHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpsHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpsHalfScalar real _ pc (Forms.ScalarFP.FcvtpsHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpsHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpsHalfScalar.tail, Forms.ScalarFP.FcvtpsHalfScalar.valid,
      Forms.ScalarFP.FcvtpsHalfScalar.dst, Forms.ScalarFP.FcvtpsHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtpsFullScalar : Forms.ScalarFP.FcvtpsFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpsFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpsFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtpsFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpsFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpsFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpsFullScalar real _ pc (Forms.ScalarFP.FcvtpsFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpsFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpsFullScalar.tail, Forms.ScalarFP.FcvtpsFullScalar.valid,
      Forms.ScalarFP.FcvtpsFullScalar.dst, Forms.ScalarFP.FcvtpsFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtpsHalfVector : Forms.ScalarFP.FcvtpsHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpsHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpsHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtpsHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpsHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpsHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpsHalfVector real _ pc (Forms.ScalarFP.FcvtpsHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpsHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpsHalfVector.tail, Forms.ScalarFP.FcvtpsHalfVector.valid,
      Forms.ScalarFP.FcvtpsHalfVector.dst, Forms.ScalarFP.FcvtpsHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtpsFullVector : Forms.ScalarFP.FcvtpsFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpsFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpsFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtpsFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtpsFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpsFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpsFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpsFullVector real _ pc (Forms.ScalarFP.FcvtpsFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpsFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpsFullVector.tail, Forms.ScalarFP.FcvtpsFullVector.valid,
      Forms.ScalarFP.FcvtpsFullVector.dst, Forms.ScalarFP.FcvtpsFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtpuHalfScalar : Forms.ScalarFP.FcvtpuHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpuHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpuHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtpuHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpuHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpuHalfScalar real _ pc (Forms.ScalarFP.FcvtpuHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpuHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpuHalfScalar.tail, Forms.ScalarFP.FcvtpuHalfScalar.valid,
      Forms.ScalarFP.FcvtpuHalfScalar.dst, Forms.ScalarFP.FcvtpuHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtpuFullScalar : Forms.ScalarFP.FcvtpuFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpuFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpuFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtpuFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpuFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpuFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpuFullScalar real _ pc (Forms.ScalarFP.FcvtpuFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpuFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpuFullScalar.tail, Forms.ScalarFP.FcvtpuFullScalar.valid,
      Forms.ScalarFP.FcvtpuFullScalar.dst, Forms.ScalarFP.FcvtpuFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtpuHalfVector : Forms.ScalarFP.FcvtpuHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpuHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpuHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtpuHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpuHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpuHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpuHalfVector real _ pc (Forms.ScalarFP.FcvtpuHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpuHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpuHalfVector.tail, Forms.ScalarFP.FcvtpuHalfVector.valid,
      Forms.ScalarFP.FcvtpuHalfVector.dst, Forms.ScalarFP.FcvtpuHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtpuFullVector : Forms.ScalarFP.FcvtpuFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtpuFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtpuFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtpuFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtpuFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtpuFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtpuFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtpuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkP.step_fcvtpuFullVector real _ pc (Forms.ScalarFP.FcvtpuFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtpuFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtpuFullVector.tail, Forms.ScalarFP.FcvtpuFullVector.valid,
      Forms.ScalarFP.FcvtpuFullVector.dst, Forms.ScalarFP.FcvtpuFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkP.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))


end IsaWitness.Release.FormsStep.SimdFpToFixedP
