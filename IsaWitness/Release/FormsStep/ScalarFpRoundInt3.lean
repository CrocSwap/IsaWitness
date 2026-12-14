/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge

/-! # `Release.FormsStep.ScalarFpRoundInt3`:
    `FormData.Step` for ScalarFP RoundInt forms (D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpRoundInt3
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge
open IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

public theorem step_Simd_FrintAVector : Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frinta_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintAVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintAVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintAVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintAVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintAVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintIVector : Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frinti_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintIVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintIVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintIVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintIVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintIVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintMVector : Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frintm_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintMVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintMVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintMVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintMVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintMVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintNVector : Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frintn_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintNVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintNVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintNVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintNVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintNVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintPVector : Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frintp_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintPVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintPVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintPVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintPVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintPVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintXVector : Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frintx_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintXVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintXVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintXVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintXVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintXVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintZVector : Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data.Step :=
  by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntFloat.step_frintz_float real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintZVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintZVector.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintZVector.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintZVector.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintZVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_SimdN_Frint32x : Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntN.step_frint32x_simd real _ pc
      (Forms.ScalarFP.SimdRoundIntegralN.Frint32x.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegralN.Frint32x.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32x.tail,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32x.dst,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32x.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRIN_vectorProg_eq ..))

public theorem step_SimdN_Frint32z : Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntN.step_frint32z_simd real _ pc
      (Forms.ScalarFP.SimdRoundIntegralN.Frint32z.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegralN.Frint32z.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32z.tail,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32z.dst,
        Forms.ScalarFP.SimdRoundIntegralN.Frint32z.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRIN_vectorProg_eq ..))

public theorem step_SimdN_Frint64x : Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntN.step_frint64x_simd real _ pc
      (Forms.ScalarFP.SimdRoundIntegralN.Frint64x.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegralN.Frint64x.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64x.tail,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64x.dst,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64x.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRIN_vectorProg_eq ..))

public theorem step_SimdN_Frint64z : Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntN.step_frint64z_simd real _ pc
      (Forms.ScalarFP.SimdRoundIntegralN.Frint64z.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegralN.Frint64z.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64z.tail,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64z.dst,
        Forms.ScalarFP.SimdRoundIntegralN.Frint64z.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRIN_vectorProg_eq ..))

end IsaWitness.Release.FormsStep.ScalarFpRoundInt3
