/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatA1: `FormData.Step` for 8 VectorArithmetic Sat forms
      (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatA1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SqaddScalar : Forms.VectorArithmetic.SqaddScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqaddScalar.geometry x).map toLaneShape =
      VectorArithSatAdd.SqaddScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqaddScalar.geometry VectorArithSatAdd.SqaddScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqaddScalar.exec.prog x =
      VectorArithSatAdd.SqaddScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqaddScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatAdd.SqaddScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqaddScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatAdd.SqaddScalar.step_sqaddScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqaddScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatAdd.SqaddScalar.step_sqaddScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqaddScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqaddVector : Forms.VectorArithmetic.SqaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqaddVector.geometry x).map toLaneShape =
      VectorArithSatAdd.SqaddVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqaddVector.geometry VectorArithSatAdd.SqaddVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqaddVector.exec.prog x =
      VectorArithSatAdd.SqaddVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqaddVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatAdd.SqaddVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqaddVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatAdd.SqaddVector.step_sqaddVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqaddVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatAdd.SqaddVector.step_sqaddVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqaddVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UqaddScalar : Forms.VectorArithmetic.UqaddScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqaddScalar.geometry x).map toLaneShape =
      VectorArithSatAdd.UqaddScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqaddScalar.geometry VectorArithSatAdd.UqaddScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UqaddScalar.exec.prog x =
      VectorArithSatAdd.UqaddScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqaddScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatAdd.UqaddScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqaddScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatAdd.UqaddScalar.step_uqaddScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqaddScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatAdd.UqaddScalar.step_uqaddScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqaddScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_UqaddVector : Forms.VectorArithmetic.UqaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqaddVector.geometry x).map toLaneShape =
      VectorArithSatAdd.UqaddVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqaddVector.geometry VectorArithSatAdd.UqaddVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqaddVector.exec.prog x =
      VectorArithSatAdd.UqaddVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqaddVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatAdd.UqaddVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqaddVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatAdd.UqaddVector.step_uqaddVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqaddVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatAdd.UqaddVector.step_uqaddVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqaddVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqsubScalar : Forms.VectorArithmetic.SqsubScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqsubScalar.geometry x).map toLaneShape =
      VectorArithSatSub.SqsubScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqsubScalar.geometry VectorArithSatSub.SqsubScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqsubScalar.exec.prog x =
      VectorArithSatSub.SqsubScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqsubScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatSub.SqsubScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqsubScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satSub_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatSub.SqsubScalar.step_sqsubScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqsubScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatSub.SqsubScalar.step_sqsubScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqsubScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqsubVector : Forms.VectorArithmetic.SqsubVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqsubVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqsubVector.geometry x).map toLaneShape =
      VectorArithSatSub.SqsubVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqsubVector.geometry VectorArithSatSub.SqsubVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqsubVector.exec.prog x =
      VectorArithSatSub.SqsubVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqsubVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatSub.SqsubVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqsubVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satSub_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatSub.SqsubVector.step_sqsubVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqsubVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatSub.SqsubVector.step_sqsubVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqsubVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UqsubScalar : Forms.VectorArithmetic.UqsubScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqsubScalar.geometry x).map toLaneShape =
      VectorArithSatSub.UqsubScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqsubScalar.geometry VectorArithSatSub.UqsubScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UqsubScalar.exec.prog x =
      VectorArithSatSub.UqsubScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqsubScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatSub.UqsubScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqsubScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satSub_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatSub.UqsubScalar.step_uqsubScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqsubScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatSub.UqsubScalar.step_uqsubScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqsubScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_UqsubVector : Forms.VectorArithmetic.UqsubVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqsubVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqsubVector.geometry x).map toLaneShape =
      VectorArithSatSub.UqsubVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UqsubVector.geometry VectorArithSatSub.UqsubVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqsubVector.exec.prog x =
      VectorArithSatSub.UqsubVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqsubVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatSub.UqsubVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqsubVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satSub_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatSub.UqsubVector.step_uqsubVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqsubVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatSub.UqsubVector.step_uqsubVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.UqsubVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatA1

