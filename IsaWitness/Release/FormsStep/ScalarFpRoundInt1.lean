/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge

/-! # `Release.FormsStep.ScalarFpRoundInt1`:
    `FormData.Step` for ScalarFP RoundInt forms (D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpRoundInt1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

public theorem step_Scalar_FrintA : Forms.ScalarFP.ScalarRoundIntegral.FrintA.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintA.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintA.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frinta real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintA.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintA.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintA.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintA.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintA.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintI : Forms.ScalarFP.ScalarRoundIntegral.FrintI.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintI.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintI.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frinti real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintI.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintI.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintI.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintI.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintI.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintM : Forms.ScalarFP.ScalarRoundIntegral.FrintM.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintM.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintM.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frintm real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintM.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintM.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintM.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintM.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintM.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintN : Forms.ScalarFP.ScalarRoundIntegral.FrintN.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintN.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintN.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frintn real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintN.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintN.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintN.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintN.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintN.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintP : Forms.ScalarFP.ScalarRoundIntegral.FrintP.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintP.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintP.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frintp real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintP.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintP.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintP.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintP.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintP.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintX : Forms.ScalarFP.ScalarRoundIntegral.FrintX.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintX.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintX.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frintx real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintX.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintX.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintX.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintX.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintX.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_Scalar_FrintZ : Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frintz real _ pc
      (Forms.ScalarFP.ScalarRoundIntegral.FrintZ.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegral.FrintZ.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegral.FrintZ.tail,
        Forms.ScalarFP.ScalarRoundIntegral.FrintZ.dst,
        Forms.ScalarFP.ScalarRoundIntegral.FrintZ.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRI_prog_eq ..))

public theorem step_ScalarN_Frint32x : Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode x) 22 1 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frint32x real _ pc
      (Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.tail,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.dst,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRIN_prog_eq ..))

public theorem step_ScalarN_Frint32z : Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode x) 22 1 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frint32z real _ pc
      (Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.tail,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.dst,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRIN_prog_eq ..))

public theorem step_ScalarN_Frint64x : Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode x) 22 1 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frint64x real _ pc
      (Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.tail,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.dst,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRIN_prog_eq ..))

public theorem step_ScalarN_Frint64z : Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data rfl x
  have h_ftype : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode x) 22 1 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpRoundInt.step_frint64z real _ pc
      (Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.encode x)
      x.ftype x.rn x.rd s ready hb hmask h_ftype h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.Impl.BtiStep.decodePrefix,
      Forms.Impl.BtiStep.bumps, Forms.Impl.BtiStep.seeFootprint, List.foldr,
      Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.body, Case.ofLawful,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.tail,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.dst,
        Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (scalarRIN_prog_eq ..))

end IsaWitness.Release.FormsStep.ScalarFpRoundInt1
