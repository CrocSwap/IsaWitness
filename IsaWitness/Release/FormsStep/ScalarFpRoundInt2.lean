/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge

/-! # `Release.FormsStep.ScalarFpRoundInt2`:
    `FormData.Step` for ScalarFP RoundInt forms (D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpRoundInt2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge
open IsaWitness.Release.FormsStep.ScalarFpRoundIntSimdBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

public theorem step_Simd_FrintAHalf : Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frinta_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintIHalf : Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frinti_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintMHalf : Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frintm_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintNHalf : Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frintn_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintPHalf : Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frintp_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintXHalf : Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frintx_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

public theorem step_Simd_FrintZHalf : Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpRoundIntHalf.step_frintz_fp16 real _ pc
      (Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.encode x)
      x.q x.rn x.rd s ready hb hmask h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.body, Case.ofLawful,
        Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.tail,
        Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.dst,
        Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdRI_vectorProg_eq ..))

end IsaWitness.Release.FormsStep.ScalarFpRoundInt2
