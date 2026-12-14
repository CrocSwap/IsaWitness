/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

/-! # `Release.FormsStep.ScalarFpFromInt`:
    `FormData.Step` for 4 ScalarFP FromInt / FromIntScaled forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpFromInt
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_Scvtf : Forms.ScalarFP.Scvtf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Scvtf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Scvtf.data rfl x
  have h_sf : fld (Forms.ScalarFP.Scvtf.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Scvtf.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Scvtf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Scvtf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpFromInt.step_scvtf real _ pc (Forms.ScalarFP.Scvtf.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Scvtf.body,
      Case.ofLawful, Forms.ScalarFP.Scvtf.tail, Forms.ScalarFP.Scvtf.valid,
      Forms.ScalarFP.Scvtf.sites, Forms.ScalarFP.Scvtf.size, Forms.ScalarFP.Scvtf.dst,
      Forms.ScalarFP.ConvertForms.invalid, Forms.ScalarFP.Convert.program,
      ScalarFpFromInt.unscaledBody, ScalarFpFromInt.unscaledTail, ScalarFpFromInt.intSize,
      FpConvertValue.program, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl)


public theorem step_Ucvtf : Forms.ScalarFP.Ucvtf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Ucvtf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Ucvtf.data rfl x
  have h_sf : fld (Forms.ScalarFP.Ucvtf.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Ucvtf.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Ucvtf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Ucvtf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpFromInt.step_ucvtf real _ pc (Forms.ScalarFP.Ucvtf.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Ucvtf.body,
      Case.ofLawful, Forms.ScalarFP.Ucvtf.tail, Forms.ScalarFP.Ucvtf.valid,
      Forms.ScalarFP.Ucvtf.sites, Forms.ScalarFP.Ucvtf.size, Forms.ScalarFP.Ucvtf.dst,
      Forms.ScalarFP.ConvertForms.invalid, Forms.ScalarFP.Convert.program,
      ScalarFpFromInt.unscaledBody, ScalarFpFromInt.unscaledTail, ScalarFpFromInt.intSize,
      FpConvertValue.program, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, convert_programAt_eq]; rfl)


public theorem step_FromIntScaled_Scvtf : Forms.ScalarFP.FromIntScaled.Scvtf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FromIntScaled.Scvtf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FromIntScaled.Scvtf.data rfl x
  have h_sf : fld (Forms.ScalarFP.FromIntScaled.Scvtf.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.FromIntScaled.Scvtf.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_scale : fld (Forms.ScalarFP.FromIntScaled.Scvtf.encode x) 10 6 = x.scale := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FromIntScaled.Scvtf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FromIntScaled.Scvtf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Scvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpFromInt.step_scvtfFix real _ pc (Forms.ScalarFP.FromIntScaled.Scvtf.encode x)
      x.sf x.ftype x.scale x.rn x.rd s ready hb hmask h_sf h_ftype h_scale h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FromIntScaled.Scvtf.body,
      Case.ofLawful, Forms.ScalarFP.FromIntScaled.Scvtf.tail,
      Forms.ScalarFP.FromIntScaled.Scvtf.sites, Forms.ScalarFP.FromIntScaled.Scvtf.dst,
      Forms.ScalarFP.FromIntScaled.reject,
      ScalarFpFromInt.scaledBody, ScalarFpFromInt.scaledTail, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype scale rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl)


public theorem step_FromIntScaled_Ucvtf : Forms.ScalarFP.FromIntScaled.Ucvtf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FromIntScaled.Ucvtf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FromIntScaled.Ucvtf.data rfl x
  have h_sf : fld (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_scale : fld (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x) 10 6 = x.scale := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.FromIntScaled.Ucvtf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpFromInt.step_ucvtfFix real _ pc (Forms.ScalarFP.FromIntScaled.Ucvtf.encode x)
      x.sf x.ftype x.scale x.rn x.rd s ready hb hmask h_sf h_ftype h_scale h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FromIntScaled.Ucvtf.body,
      Case.ofLawful, Forms.ScalarFP.FromIntScaled.Ucvtf.tail,
      Forms.ScalarFP.FromIntScaled.Ucvtf.sites, Forms.ScalarFP.FromIntScaled.Ucvtf.dst,
      Forms.ScalarFP.FromIntScaled.reject,
      ScalarFpFromInt.scaledBody, ScalarFpFromInt.scaledTail, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype scale rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, fromIntScaled_byWidth_eq]; rfl)

end IsaWitness.Release.FormsStep.ScalarFpFromInt
