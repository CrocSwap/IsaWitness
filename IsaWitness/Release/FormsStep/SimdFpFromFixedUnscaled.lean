/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

/-! # `Release.FormsStep.SimdFpFromFixedUnscaled`:
    `FormData.Step` for 8 SimdFp UnscaledFromFixed forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpFromFixedUnscaled
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl


public theorem step_SimdUnscaledFromFixed_ScvtfScalarHalf :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data rfl x
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_sisd_half real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdUnscaled_converted_eq _ _ _ _ _ _ _ _))


public theorem step_SimdUnscaledFromFixed_ScvtfScalarFloat :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data rfl x
  have h_sz : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_sisd_float real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.encode x)
      x.rn x.rd x.sz s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.src]
    simp only [hlaw, ↓reduceDIte]
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz
    · simp only [hsz, BitVec.reduceBEq, ↓reduceIte, simdUnscaled_converted_eq]; rfl
    · simp only [hsz, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        simdUnscaled_converted_eq]; rfl)


public theorem step_SimdUnscaledFromFixed_ScvtfVectorHalf :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_simd_half real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.encode x)
      x.rn x.rd x.q s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdUnscaled_converted_eq _ _ _ _ _ _ _ _))


public theorem step_SimdUnscaledFromFixed_ScvtfVectorFloat :
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data rfl x
  have h_sz : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_q : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_simd_float real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.encode x)
      x.rn x.rd x.sz x.q s ready hb hmask h_sz h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.src]
    simp only [hlaw, ↓reduceDIte]
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz
    · simp only [hsz, BitVec.reduceBEq, ↓reduceIte, simdUnscaled_converted_eq]; rfl
    · simp only [hsz, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        simdUnscaled_converted_eq]; rfl)


public theorem step_SimdUnscaledFromFixed_UcvtfScalarHalf :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data rfl x
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_sisd_half real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdUnscaled_converted_eq _ _ _ _ _ _ _ _))


public theorem step_SimdUnscaledFromFixed_UcvtfScalarFloat :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data rfl x
  have h_sz : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_sisd_float real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.encode x)
      x.rn x.rd x.sz s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.src]
    simp only [hlaw, ↓reduceDIte]
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz
    · simp only [hsz, BitVec.reduceBEq, ↓reduceIte, simdUnscaled_converted_eq]; rfl
    · simp only [hsz, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        simdUnscaled_converted_eq]; rfl)


public theorem step_SimdUnscaledFromFixed_UcvtfVectorHalf :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_simd_half real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.encode x)
      x.rn x.rd x.q s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdUnscaled_converted_eq _ _ _ _ _ _ _ _))


public theorem step_SimdUnscaledFromFixed_UcvtfVectorFloat :
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data rfl x
  have h_sz : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_q : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_simd_float real _ pc
      (Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.encode x)
      x.rn x.rd x.sz x.q s ready hb hmask h_sz h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
    Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.dst,
      Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.src]
    simp only [hlaw, ↓reduceDIte]
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz
    · simp only [hsz, BitVec.reduceBEq, ↓reduceIte, simdUnscaled_converted_eq]; rfl
    · simp only [hsz, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        simdUnscaled_converted_eq]; rfl)

end IsaWitness.Release.FormsStep.SimdFpFromFixedUnscaled
