/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatImm: `FormData.Step` for all 6 SatImm forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatImm
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SqshlImmediateScalar :
        Forms.VectorArithmetic.SqshlImmediateScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshlImmediateScalar.selected x.immh).map toLaneShape =
      VectorArithSatImm.SqshlImmediateScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqshlImmediateScalar.selected
        VectorArithSatImm.SqshlImmediateScalar.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hpre : Forms.VectorArithmetic.SqshlImmediateScalar.decodeDraws x.immh =
      VectorArithSatImm.SqshlImmediateScalar.decodeDraws x.immh := by
    unfold Forms.VectorArithmetic.SqshlImmediateScalar.decodeDraws
        VectorArithSatImm.SqshlImmediateScalar.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.SqshlImmediateScalar.selected x.immh <;> rfl
  have hp : Forms.VectorArithmetic.SqshlImmediateScalar.exec.prog x =
      VectorArithSatImm.SqshlImmediateScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshlImmediateScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.SqshlImmediateScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshlImmediateScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshlImmediateScalar.step_sqshlImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshlImmediateScalar.step_sqshlImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshlImmediateScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SqshlImmediateVector :
        Forms.VectorArithmetic.SqshlImmediateVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.encode,
        Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.encode,
        Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.encode,
        Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.encode,
        Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.encode,
        Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshlImmediateVector.selected x.immh x.q).map toLaneShape =
      VectorArithSatImm.SqshlImmediateVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshlImmediateVector.selected
        VectorArithSatImm.SqshlImmediateVector.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingImmediateForms.hiSize x.immh =
        VectorArithSatImm.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatImm.hiSize x.immh) (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatImm.hiSize x.immh) (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hpre : Forms.VectorArithmetic.SqshlImmediateVector.decodeDraws x.immh x.q =
      VectorArithSatImm.SqshlImmediateVector.decodeDraws x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshlImmediateVector.decodeDraws
        VectorArithSatImm.SqshlImmediateVector.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.SqshlImmediateVector.selected x.immh x.q <;> rfl
  have hp : Forms.VectorArithmetic.SqshlImmediateVector.exec.prog x =
      VectorArithSatImm.SqshlImmediateVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshlImmediateVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.SqshlImmediateVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshlImmediateVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlImmediateVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshlImmediateVector.step_sqshlImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshlImmediateVector.step_sqshlImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.SqshlImmediateVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_SqshluImmediateScalar :
        Forms.VectorArithmetic.SqshluImmediateScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshluImmediateScalar.selected x.immh).map toLaneShape =
      VectorArithSatImm.SqshluImmediateScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqshluImmediateScalar.selected
        VectorArithSatImm.SqshluImmediateScalar.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hpre : Forms.VectorArithmetic.SqshluImmediateScalar.decodeDraws x.immh =
      VectorArithSatImm.SqshluImmediateScalar.decodeDraws x.immh := by
    unfold Forms.VectorArithmetic.SqshluImmediateScalar.decodeDraws
        VectorArithSatImm.SqshluImmediateScalar.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.SqshluImmediateScalar.selected x.immh <;> rfl
  have hp : Forms.VectorArithmetic.SqshluImmediateScalar.exec.prog x =
      VectorArithSatImm.SqshluImmediateScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshluImmediateScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.SqshluImmediateScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshluImmediateScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshluImmediateScalar.step_sqshluImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshluImmediateScalar.step_sqshluImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshluImmediateScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SqshluImmediateVector :
        Forms.VectorArithmetic.SqshluImmediateVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.encode,
        Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.encode,
        Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.encode,
        Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.encode,
        Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.encode,
        Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshluImmediateVector.selected x.immh x.q).map toLaneShape =
      VectorArithSatImm.SqshluImmediateVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshluImmediateVector.selected
        VectorArithSatImm.SqshluImmediateVector.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingImmediateForms.hiSize x.immh =
        VectorArithSatImm.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatImm.hiSize x.immh) (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatImm.hiSize x.immh) (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hpre : Forms.VectorArithmetic.SqshluImmediateVector.decodeDraws x.immh x.q =
      VectorArithSatImm.SqshluImmediateVector.decodeDraws x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshluImmediateVector.decodeDraws
        VectorArithSatImm.SqshluImmediateVector.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.SqshluImmediateVector.selected x.immh x.q <;> rfl
  have hp : Forms.VectorArithmetic.SqshluImmediateVector.exec.prog x =
      VectorArithSatImm.SqshluImmediateVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshluImmediateVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.SqshluImmediateVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshluImmediateVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshluImmediateVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshluImmediateVector.step_sqshluImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.SqshluImmediateVector.step_sqshluImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.SqshluImmediateVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_UqshlImmediateScalar :
        Forms.VectorArithmetic.UqshlImmediateScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshlImmediateScalar.selected x.immh).map toLaneShape =
      VectorArithSatImm.UqshlImmediateScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.UqshlImmediateScalar.selected
        VectorArithSatImm.UqshlImmediateScalar.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hpre : Forms.VectorArithmetic.UqshlImmediateScalar.decodeDraws x.immh =
      VectorArithSatImm.UqshlImmediateScalar.decodeDraws x.immh := by
    unfold Forms.VectorArithmetic.UqshlImmediateScalar.decodeDraws
        VectorArithSatImm.UqshlImmediateScalar.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.UqshlImmediateScalar.selected x.immh <;> rfl
  have hp : Forms.VectorArithmetic.UqshlImmediateScalar.exec.prog x =
      VectorArithSatImm.UqshlImmediateScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshlImmediateScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.UqshlImmediateScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshlImmediateScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.UqshlImmediateScalar.step_uqshlImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.UqshlImmediateScalar.step_uqshlImmediateScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshlImmediateScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_UqshlImmediateVector :
        Forms.VectorArithmetic.UqshlImmediateVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.encode,
        Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.encode,
        Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.encode,
        Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.encode,
        Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.encode,
        Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshlImmediateVector.selected x.immh x.q).map toLaneShape =
      VectorArithSatImm.UqshlImmediateVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.UqshlImmediateVector.selected
        VectorArithSatImm.UqshlImmediateVector.selected
    by_cases hcond : (x.immh == 0#4) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingImmediateForms.hiSize x.immh =
        VectorArithSatImm.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatImm.hiSize x.immh) (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatImm.hiSize x.immh) (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hpre : Forms.VectorArithmetic.UqshlImmediateVector.decodeDraws x.immh x.q =
      VectorArithSatImm.UqshlImmediateVector.decodeDraws x.immh x.q := by
    unfold Forms.VectorArithmetic.UqshlImmediateVector.decodeDraws
        VectorArithSatImm.UqshlImmediateVector.decodeDraws
    rw [← hg]; cases Forms.VectorArithmetic.UqshlImmediateVector.selected x.immh x.q <;> rfl
  have hp : Forms.VectorArithmetic.UqshlImmediateVector.exec.prog x =
      VectorArithSatImm.UqshlImmediateVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshlImmediateVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatImm.UqshlImmediateVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshlImmediateVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satImmLeft_value_eq g _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlImmediateVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]; rw [hpre]
    exact VectorArithSatImm.UqshlImmediateVector.step_uqshlImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]; rw [hpre]
    exact VectorArithSatImm.UqshlImmediateVector.step_uqshlImmediateVector x.q x.immh x.immb
        x.rn x.rd
      (Forms.VectorArithmetic.UqshlImmediateVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

end IsaWitness.Release.FormsStep.VectorArithSatImm

