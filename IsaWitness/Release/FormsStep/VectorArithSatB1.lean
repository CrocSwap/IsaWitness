/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatB1: `FormData.Step` for 8 VectorArithmetic Sat forms
      (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatB1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SqshlScalar : Forms.VectorArithmetic.SqshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftSat.SqshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqshlScalar.geometry VectorArithSatShiftSat.SqshlScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqshlScalar.exec.prog x =
      VectorArithSatShiftSat.SqshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.SqshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.SqshlScalar.step_sqshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.SqshlScalar.step_sqshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqshlVector : Forms.VectorArithmetic.SqshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftSat.SqshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqshlVector.geometry VectorArithSatShiftSat.SqshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqshlVector.exec.prog x =
      VectorArithSatShiftSat.SqshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.SqshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.SqshlVector.step_sqshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.SqshlVector.step_sqshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UqshlScalar : Forms.VectorArithmetic.UqshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftSat.UqshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqshlScalar.geometry VectorArithSatShiftSat.UqshlScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UqshlScalar.exec.prog x =
      VectorArithSatShiftSat.UqshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.UqshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.UqshlScalar.step_uqshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.UqshlScalar.step_uqshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_UqshlVector : Forms.VectorArithmetic.UqshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftSat.UqshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqshlVector.geometry VectorArithSatShiftSat.UqshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqshlVector.exec.prog x =
      VectorArithSatShiftSat.UqshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.UqshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.UqshlVector.step_uqshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.UqshlVector.step_uqshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqrshlScalar : Forms.VectorArithmetic.SqrshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftSat.SqrshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrshlScalar.geometry VectorArithSatShiftSat.SqrshlScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqrshlScalar.exec.prog x =
      VectorArithSatShiftSat.SqrshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.SqrshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.SqrshlScalar.step_sqrshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.SqrshlScalar.step_sqrshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqrshlVector : Forms.VectorArithmetic.SqrshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftSat.SqrshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrshlVector.geometry VectorArithSatShiftSat.SqrshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqrshlVector.exec.prog x =
      VectorArithSatShiftSat.SqrshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.SqrshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.SqrshlVector.step_sqrshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.SqrshlVector.step_sqrshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UqrshlScalar : Forms.VectorArithmetic.UqrshlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqrshlScalar.geometry x).map toLaneShape =
      VectorArithSatShiftSat.UqrshlScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqrshlScalar.geometry VectorArithSatShiftSat.UqrshlScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UqrshlScalar.exec.prog x =
      VectorArithSatShiftSat.UqrshlScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqrshlScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.UqrshlScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqrshlScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.UqrshlScalar.step_uqrshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqrshlScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.UqrshlScalar.step_uqrshlScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqrshlScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_UqrshlVector : Forms.VectorArithmetic.UqrshlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshlVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqrshlVector.geometry x).map toLaneShape =
      VectorArithSatShiftSat.UqrshlVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqrshlVector.geometry VectorArithSatShiftSat.UqrshlVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqrshlVector.exec.prog x =
      VectorArithSatShiftSat.UqrshlVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqrshlVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatShiftSat.UqrshlVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqrshlVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => variableShift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatShiftSat.UqrshlVector.step_uqrshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqrshlVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatShiftSat.UqrshlVector.step_uqrshlVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqrshlVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatB1

