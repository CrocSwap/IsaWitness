/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.ScalarFpToFixed1`:
    `FormData.Step` for 6 ScalarFP ToFixed forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpToFixed1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_Fcvtas : Forms.ScalarFP.Fcvtas.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtas.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtas.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtas.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtas.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtas.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtas.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtas.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtas.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtas.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtas.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtas real _ pc (Forms.ScalarFP.Fcvtas.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtas.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtas.tail, Forms.ScalarFP.Fcvtas.valid,
      Forms.ScalarFP.Fcvtas.sites, Forms.ScalarFP.Fcvtas.size, Forms.ScalarFP.Fcvtas.src,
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

public theorem step_Fcvtau : Forms.ScalarFP.Fcvtau.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtau.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtau.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtau.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtau.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtau.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtau.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtau.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtau.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtau.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtau.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtau real _ pc (Forms.ScalarFP.Fcvtau.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtau.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtau.tail, Forms.ScalarFP.Fcvtau.valid,
      Forms.ScalarFP.Fcvtau.sites, Forms.ScalarFP.Fcvtau.size, Forms.ScalarFP.Fcvtau.src,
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

public theorem step_Fcvtms : Forms.ScalarFP.Fcvtms.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtms.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtms.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtms.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtms.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtms.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtms.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtms.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtms.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtms.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtms.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtms real _ pc (Forms.ScalarFP.Fcvtms.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtms.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtms.tail, Forms.ScalarFP.Fcvtms.valid,
      Forms.ScalarFP.Fcvtms.sites, Forms.ScalarFP.Fcvtms.size, Forms.ScalarFP.Fcvtms.src,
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

public theorem step_Fcvtmu : Forms.ScalarFP.Fcvtmu.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtmu.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtmu.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtmu.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtmu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtmu.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtmu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtmu.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtmu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtmu.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtmu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtmu real _ pc (Forms.ScalarFP.Fcvtmu.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtmu.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtmu.tail, Forms.ScalarFP.Fcvtmu.valid,
      Forms.ScalarFP.Fcvtmu.sites, Forms.ScalarFP.Fcvtmu.size, Forms.ScalarFP.Fcvtmu.src,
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

public theorem step_Fcvtns : Forms.ScalarFP.Fcvtns.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtns.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtns.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtns.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtns.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtns.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtns.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtns.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtns.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtns.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtns.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtns real _ pc (Forms.ScalarFP.Fcvtns.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtns.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtns.tail, Forms.ScalarFP.Fcvtns.valid,
      Forms.ScalarFP.Fcvtns.sites, Forms.ScalarFP.Fcvtns.size, Forms.ScalarFP.Fcvtns.src,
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

public theorem step_Fcvtnu : Forms.ScalarFP.Fcvtnu.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtnu.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtnu.data rfl x
  have h_sf : fld (Forms.ScalarFP.Fcvtnu.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtnu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.Fcvtnu.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtnu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtnu.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtnu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtnu.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtnu.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpToFixed.step_fcvtnu real _ pc (Forms.ScalarFP.Fcvtnu.encode x)
      x.sf x.ftype x.rn x.rd s ready hb hmask h_sf h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtnu.body,
      Case.ofLawful, Forms.ScalarFP.Fcvtnu.tail, Forms.ScalarFP.Fcvtnu.valid,
      Forms.ScalarFP.Fcvtnu.sites, Forms.ScalarFP.Fcvtnu.size, Forms.ScalarFP.Fcvtnu.src,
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


end IsaWitness.Release.FormsStep.ScalarFpToFixed1
