/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedN`:
    `FormData.Step` for 8 SimdFpToFixedN forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedN
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_FcvtnsHalfScalar : Forms.ScalarFP.FcvtnsHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnsHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnsHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtnsHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnsHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnsHalfScalar real _ pc (Forms.ScalarFP.FcvtnsHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnsHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnsHalfScalar.tail, Forms.ScalarFP.FcvtnsHalfScalar.valid,
      Forms.ScalarFP.FcvtnsHalfScalar.dst, Forms.ScalarFP.FcvtnsHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtnsFullScalar : Forms.ScalarFP.FcvtnsFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnsFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnsFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtnsFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnsFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnsFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnsFullScalar real _ pc (Forms.ScalarFP.FcvtnsFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnsFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnsFullScalar.tail, Forms.ScalarFP.FcvtnsFullScalar.valid,
      Forms.ScalarFP.FcvtnsFullScalar.dst, Forms.ScalarFP.FcvtnsFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtnsHalfVector : Forms.ScalarFP.FcvtnsHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnsHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnsHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtnsHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnsHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnsHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnsHalfVector real _ pc (Forms.ScalarFP.FcvtnsHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnsHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnsHalfVector.tail, Forms.ScalarFP.FcvtnsHalfVector.valid,
      Forms.ScalarFP.FcvtnsHalfVector.dst, Forms.ScalarFP.FcvtnsHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtnsFullVector : Forms.ScalarFP.FcvtnsFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnsFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnsFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtnsFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtnsFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnsFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnsFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnsFullVector real _ pc (Forms.ScalarFP.FcvtnsFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnsFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnsFullVector.tail, Forms.ScalarFP.FcvtnsFullVector.valid,
      Forms.ScalarFP.FcvtnsFullVector.dst, Forms.ScalarFP.FcvtnsFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtnuHalfScalar : Forms.ScalarFP.FcvtnuHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnuHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnuHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtnuHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnuHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnuHalfScalar real _ pc (Forms.ScalarFP.FcvtnuHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnuHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnuHalfScalar.tail, Forms.ScalarFP.FcvtnuHalfScalar.valid,
      Forms.ScalarFP.FcvtnuHalfScalar.dst, Forms.ScalarFP.FcvtnuHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtnuFullScalar : Forms.ScalarFP.FcvtnuFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnuFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnuFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtnuFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnuFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnuFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnuFullScalar real _ pc (Forms.ScalarFP.FcvtnuFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnuFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnuFullScalar.tail, Forms.ScalarFP.FcvtnuFullScalar.valid,
      Forms.ScalarFP.FcvtnuFullScalar.dst, Forms.ScalarFP.FcvtnuFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtnuHalfVector : Forms.ScalarFP.FcvtnuHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnuHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnuHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtnuHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnuHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnuHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnuHalfVector real _ pc (Forms.ScalarFP.FcvtnuHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnuHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnuHalfVector.tail, Forms.ScalarFP.FcvtnuHalfVector.valid,
      Forms.ScalarFP.FcvtnuHalfVector.dst, Forms.ScalarFP.FcvtnuHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtnuFullVector : Forms.ScalarFP.FcvtnuFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtnuFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtnuFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtnuFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtnuFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtnuFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtnuFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtnuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkN.step_fcvtnuFullVector real _ pc (Forms.ScalarFP.FcvtnuFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtnuFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtnuFullVector.tail, Forms.ScalarFP.FcvtnuFullVector.valid,
      Forms.ScalarFP.FcvtnuFullVector.dst, Forms.ScalarFP.FcvtnuFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkN.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))


end IsaWitness.Release.FormsStep.SimdFpToFixedN
