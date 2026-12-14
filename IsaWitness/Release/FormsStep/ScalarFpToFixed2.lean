/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.ScalarFpToFixed2`:
    `FormData.Step` for 6 ScalarFP ToFixed + Scaled forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpToFixed2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_Fcvtps : Forms.ScalarFP.Fcvtps.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtps.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtps.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtps.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtps.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtps.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtps.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtps.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtps.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtps.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtps.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtps real _ pc (Forms.ScalarFP.Fcvtps.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtps.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtps.tail, Forms.ScalarFP.Fcvtps.valid,
      Forms.ScalarFP.Fcvtps.sites, Forms.ScalarFP.Fcvtps.size, Forms.ScalarFP.Fcvtps.src,
      Forms.ScalarFP.ToFixedForms.invalid, Forms.ScalarFP.ToIntForms.invalid,
      Forms.ScalarFP.ToInt.programWithRounding, Forms.ScalarFP.ToInt.program,
      ScalarFpToFixed.unscaledBody, ScalarFpToFixed.unscaledTail, ScalarFpToFixed.intSize,
      FpToIntValue.programWithRounding, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl)

public theorem step_Fcvtpu : Forms.ScalarFP.Fcvtpu.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtpu.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtpu.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtpu.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtpu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtpu.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtpu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtpu.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtpu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtpu.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtpu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtpu real _ pc (Forms.ScalarFP.Fcvtpu.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtpu.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtpu.tail, Forms.ScalarFP.Fcvtpu.valid,
      Forms.ScalarFP.Fcvtpu.sites, Forms.ScalarFP.Fcvtpu.size, Forms.ScalarFP.Fcvtpu.src,
      Forms.ScalarFP.ToFixedForms.invalid, Forms.ScalarFP.ToIntForms.invalid,
      Forms.ScalarFP.ToInt.programWithRounding, Forms.ScalarFP.ToInt.program,
      ScalarFpToFixed.unscaledBody, ScalarFpToFixed.unscaledTail, ScalarFpToFixed.intSize,
      FpToIntValue.programWithRounding, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl)

public theorem step_Fcvtzs : Forms.ScalarFP.Fcvtzs.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtzs.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtzs.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtzs.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtzs.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtzs.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtzs.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtzs real _ pc (Forms.ScalarFP.Fcvtzs.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtzs.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtzs.tail, Forms.ScalarFP.Fcvtzs.valid,
      Forms.ScalarFP.Fcvtzs.sites, Forms.ScalarFP.Fcvtzs.size, Forms.ScalarFP.Fcvtzs.src,
      Forms.ScalarFP.ToFixedForms.invalid, Forms.ScalarFP.ToIntForms.invalid,
      Forms.ScalarFP.ToInt.programWithRounding, Forms.ScalarFP.ToInt.program,
      ScalarFpToFixed.unscaledBody, ScalarFpToFixed.unscaledTail, ScalarFpToFixed.intSize,
      FpToIntValue.programWithRounding, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl)

public theorem step_Fcvtzu : Forms.ScalarFP.Fcvtzu.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtzu.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtzu.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtzu.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtzu.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtzu.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtzu.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtzu real _ pc (Forms.ScalarFP.Fcvtzu.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtzu.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtzu.tail, Forms.ScalarFP.Fcvtzu.valid,
      Forms.ScalarFP.Fcvtzu.sites, Forms.ScalarFP.Fcvtzu.size, Forms.ScalarFP.Fcvtzu.src,
      Forms.ScalarFP.ToFixedForms.invalid, Forms.ScalarFP.ToIntForms.invalid,
      Forms.ScalarFP.ToInt.programWithRounding, Forms.ScalarFP.ToInt.program,
      ScalarFpToFixed.unscaledBody, ScalarFpToFixed.unscaledTail, ScalarFpToFixed.intSize,
      FpToIntValue.programWithRounding, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      rcases ScalarFpKit.bit1_cases sf with rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toInt_programCore_eq]; rfl)

public theorem step_ToIntScaled_Fcvtzs : Forms.ScalarFP.ToIntScaled.Fcvtzs.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ToIntScaled.Fcvtzs.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.ToIntScaled.Fcvtzs.data rfl x
  have h_sf : fld (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_scale : fld (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x) 10 6 = x.scale := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtzsFix real _ pc (Forms.ScalarFP.ToIntScaled.Fcvtzs.encode x)
      x.sf x.ftype x.scale x.rn x.rd s ready hb hmask h_sf h_ftype h_scale h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.ToIntScaled.Fcvtzs.body,
      Case.ofLawful, Forms.ScalarFP.ToIntScaled.Fcvtzs.tail,
      Forms.ScalarFP.ToIntScaled.Fcvtzs.sites,
      Forms.ScalarFP.ToIntScaled.Fcvtzs.src, Forms.ScalarFP.ToIntScaled.reject,
      ScalarFpToFixed.scaledBody, ScalarFpToFixed.scaledTail, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype scale rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl)

public theorem step_ToIntScaled_Fcvtzu : Forms.ScalarFP.ToIntScaled.Fcvtzu.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ToIntScaled.Fcvtzu.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.ToIntScaled.Fcvtzu.data rfl x
  have h_sf : fld (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_scale : fld (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x) 10 6 = x.scale := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.ToIntScaled.Fcvtzu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtzuFix real _ pc (Forms.ScalarFP.ToIntScaled.Fcvtzu.encode x)
      x.sf x.ftype x.scale x.rn x.rd s ready hb hmask h_sf h_ftype h_scale h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.ToIntScaled.Fcvtzu.body,
      Case.ofLawful, Forms.ScalarFP.ToIntScaled.Fcvtzu.tail,
      Forms.ScalarFP.ToIntScaled.Fcvtzu.sites,
      Forms.ScalarFP.ToIntScaled.Fcvtzu.src, Forms.ScalarFP.ToIntScaled.reject,
      ScalarFpToFixed.scaledBody, ScalarFpToFixed.scaledTail, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    cases x with | mk sf ftype scale rn rd =>
    rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl
    · rfl
    · simp only [Forms.ScalarFP.Format.select, FpKit.Format.select, toIntScaled_byWidth_eq]; rfl)


end IsaWitness.Release.FormsStep.ScalarFpToFixed2
