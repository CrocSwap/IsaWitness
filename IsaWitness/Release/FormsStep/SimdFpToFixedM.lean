/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.SimdFpToFixedM`:
    `FormData.Step` for 8 SimdFpToFixedM forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpToFixedM
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_FcvtmsHalfScalar : Forms.ScalarFP.FcvtmsHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmsHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmsHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtmsHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmsHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmsHalfScalar real _ pc (Forms.ScalarFP.FcvtmsHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmsHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmsHalfScalar.tail, Forms.ScalarFP.FcvtmsHalfScalar.valid,
      Forms.ScalarFP.FcvtmsHalfScalar.dst, Forms.ScalarFP.FcvtmsHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtmsFullScalar : Forms.ScalarFP.FcvtmsFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmsFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmsFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtmsFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmsFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmsFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmsFullScalar real _ pc (Forms.ScalarFP.FcvtmsFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmsFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmsFullScalar.tail, Forms.ScalarFP.FcvtmsFullScalar.valid,
      Forms.ScalarFP.FcvtmsFullScalar.dst, Forms.ScalarFP.FcvtmsFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtmsHalfVector : Forms.ScalarFP.FcvtmsHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmsHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmsHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtmsHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmsHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmsHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmsHalfVector real _ pc (Forms.ScalarFP.FcvtmsHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmsHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmsHalfVector.tail, Forms.ScalarFP.FcvtmsHalfVector.valid,
      Forms.ScalarFP.FcvtmsHalfVector.dst, Forms.ScalarFP.FcvtmsHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtmsFullVector : Forms.ScalarFP.FcvtmsFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmsFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmsFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtmsFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtmsFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmsFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmsFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmsFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmsFullVector real _ pc (Forms.ScalarFP.FcvtmsFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmsFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmsFullVector.tail, Forms.ScalarFP.FcvtmsFullVector.valid,
      Forms.ScalarFP.FcvtmsFullVector.dst, Forms.ScalarFP.FcvtmsFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtmuHalfScalar : Forms.ScalarFP.FcvtmuHalfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmuHalfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmuHalfScalar.data rfl x
  have h_rn : fld (Forms.ScalarFP.FcvtmuHalfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmuHalfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuHalfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmuHalfScalar real _ pc (Forms.ScalarFP.FcvtmuHalfScalar.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmuHalfScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmuHalfScalar.tail, Forms.ScalarFP.FcvtmuHalfScalar.valid,
      Forms.ScalarFP.FcvtmuHalfScalar.dst, Forms.ScalarFP.FcvtmuHalfScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyHalfScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk rn rd =>
    simp only [simdToFixed_programAt_eq]; rfl)

public theorem step_FcvtmuFullScalar : Forms.ScalarFP.FcvtmuFullScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmuFullScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmuFullScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtmuFullScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmuFullScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmuFullScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmuFullScalar real _ pc (Forms.ScalarFP.FcvtmuFullScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmuFullScalar.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmuFullScalar.tail, Forms.ScalarFP.FcvtmuFullScalar.valid,
      Forms.ScalarFP.FcvtmuFullScalar.dst, Forms.ScalarFP.FcvtmuFullScalar.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyFullScalar, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk sz rn rd =>
    rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtmuHalfVector : Forms.ScalarFP.FcvtmuHalfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmuHalfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmuHalfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtmuHalfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmuHalfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmuHalfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuHalfVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmuHalfVector real _ pc (Forms.ScalarFP.FcvtmuHalfVector.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmuHalfVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmuHalfVector.tail, Forms.ScalarFP.FcvtmuHalfVector.valid,
      Forms.ScalarFP.FcvtmuHalfVector.dst, Forms.ScalarFP.FcvtmuHalfVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyHalfVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))

public theorem step_FcvtmuFullVector : Forms.ScalarFP.FcvtmuFullVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtmuFullVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtmuFullVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtmuFullVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtmuFullVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtmuFullVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtmuFullVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtmuFullVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpBulkM.step_fcvtmuFullVector real _ pc (Forms.ScalarFP.FcvtmuFullVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtmuFullVector.body,
      Case.ofLawful, Forms.ScalarFP.FcvtmuFullVector.tail, Forms.ScalarFP.FcvtmuFullVector.valid,
      Forms.ScalarFP.FcvtmuFullVector.dst, Forms.ScalarFP.FcvtmuFullVector.src,
      Forms.ScalarFP.SimdToFixedForms.invalid, Forms.ScalarFP.SimdToFixed.bulkProgram,
      FpSimdToFixedValue.bulkProgram,
      SimdFpBulkM.bodyFullVector, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    cases x with | mk q sz rn rd =>
    rcases ScalarFpKit.bit1_cases q with rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sz with rfl | rfl <;> (
      simp (config := {decide := true}) only [simdToFixed_programAt_eq, ↓reduceIte]; rfl))


end IsaWitness.Release.FormsStep.SimdFpToFixedM
