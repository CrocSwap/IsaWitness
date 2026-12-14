/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatB2: `FormData.Step` for 7 VectorArithmetic Sat forms
      (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatB2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SshlScalar : Forms.VectorArithmetic.SshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.SshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SshlScalar.geometry VectorArithSatShiftWrap.SshlScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SshlScalar.exec.prog x =
      VectorArithSatShiftWrap.SshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.SshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.SshlScalar.step_sshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.SshlScalar.step_sshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SshlVector : Forms.VectorArithmetic.SshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.SshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SshlVector.geometry VectorArithSatShiftWrap.SshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SshlVector.exec.prog x =
      VectorArithSatShiftWrap.SshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.SshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.SshlVector.step_sshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.SshlVector.step_sshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SrshlScalar : Forms.VectorArithmetic.SrshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SrshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.SrshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SrshlScalar.geometry VectorArithSatShiftWrap.SrshlScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SrshlScalar.exec.prog x =
      VectorArithSatShiftWrap.SrshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SrshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.SrshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SrshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.SrshlScalar.step_srshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SrshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.SrshlScalar.step_srshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SrshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SrshlVector : Forms.VectorArithmetic.SrshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SrshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.SrshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SrshlVector.geometry VectorArithSatShiftWrap.SrshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SrshlVector.exec.prog x =
      VectorArithSatShiftWrap.SrshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SrshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.SrshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SrshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.SrshlVector.step_srshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SrshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.SrshlVector.step_srshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SrshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UrshlScalar : Forms.VectorArithmetic.UrshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UrshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.UrshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UrshlScalar.geometry VectorArithSatShiftWrap.UrshlScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UrshlScalar.exec.prog x =
      VectorArithSatShiftWrap.UrshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UrshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.UrshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UrshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.UrshlScalar.step_urshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UrshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.UrshlScalar.step_urshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UrshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_UrshlVector : Forms.VectorArithmetic.UrshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UrshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.UrshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UrshlVector.geometry VectorArithSatShiftWrap.UrshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UrshlVector.exec.prog x =
      VectorArithSatShiftWrap.UrshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UrshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.UrshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UrshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.UrshlVector.step_urshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UrshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.UrshlVector.step_urshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UrshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UshlScalar : Forms.VectorArithmetic.UshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftWrap.UshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UshlScalar.geometry VectorArithSatShiftWrap.UshlScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UshlScalar.exec.prog x =
      VectorArithSatShiftWrap.UshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftWrap.UshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftWrap.UshlScalar.step_ushlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftWrap.UshlScalar.step_ushlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatB2

