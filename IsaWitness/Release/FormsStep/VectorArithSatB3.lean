/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatB3: `FormData.Step` for 8 VectorArithmetic Sat forms
      (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatB3
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SqdmulhScalar : Forms.VectorArithmetic.SqdmulhScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqdmulhScalar.geometry x).map toLaneShape =
      VectorArithSatMulHigh.SqdmulhScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqdmulhScalar.geometry
      VectorArithSatMulHigh.SqdmulhScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqdmulhScalar.exec.prog x =
      VectorArithSatMulHigh.SqdmulhScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmulhScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMulHigh.SqdmulhScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqdmulhScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHigh_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHigh.SqdmulhScalar.step_sqdmulhScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHigh.SqdmulhScalar.step_sqdmulhScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqdmulhVector : Forms.VectorArithmetic.SqdmulhVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqdmulhVector.geometry x).map toLaneShape =
      VectorArithSatMulHigh.SqdmulhVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqdmulhVector.geometry
      VectorArithSatMulHigh.SqdmulhVector.geometry
    split
    · rfl
    · rw [← layout_eq x.size (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        x.size (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqdmulhVector.exec.prog x =
      VectorArithSatMulHigh.SqdmulhVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmulhVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMulHigh.SqdmulhVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqdmulhVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHigh_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHigh.SqdmulhVector.step_sqdmulhVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHigh.SqdmulhVector.step_sqdmulhVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqrdmulhScalar : Forms.VectorArithmetic.SqrdmulhScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmulhScalar.geometry x).map toLaneShape =
      VectorArithSatMulHigh.SqrdmulhScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmulhScalar.geometry
      VectorArithSatMulHigh.SqrdmulhScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqrdmulhScalar.exec.prog x =
      VectorArithSatMulHigh.SqrdmulhScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmulhScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHigh.SqrdmulhScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmulhScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHigh_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHigh.SqrdmulhScalar.step_sqrdmulhScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHigh.SqrdmulhScalar.step_sqrdmulhScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqrdmulhVector : Forms.VectorArithmetic.SqrdmulhVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmulhVector.geometry x).map toLaneShape =
      VectorArithSatMulHigh.SqrdmulhVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmulhVector.geometry
      VectorArithSatMulHigh.SqrdmulhVector.geometry
    split
    · rfl
    · rw [← layout_eq x.size (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        x.size (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqrdmulhVector.exec.prog x =
      VectorArithSatMulHigh.SqrdmulhVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmulhVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHigh.SqrdmulhVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmulhVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHigh_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHigh.SqrdmulhVector.step_sqrdmulhVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHigh.SqrdmulhVector.step_sqrdmulhVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqrdmlahScalar : Forms.VectorArithmetic.SqrdmlahScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmlahScalar.geometry x).map toLaneShape =
      VectorArithSatMulHighAcc.SqrdmlahScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmlahScalar.geometry
      VectorArithSatMulHighAcc.SqrdmlahScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqrdmlahScalar.gatedExec.prog x =
      VectorArithSatMulHighAcc.SqrdmlahScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmlahScalar.gatedExec,
      Forms.VectorArithmetic.SqrdmlahScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHighAcc.SqrdmlahScalar.prog]
    refine congrArg (fun p => Prog.test _ p _) ?_; dsimp only
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmlahScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHighAcc_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlahScalar.step_sqrdmlahScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlahScalar.step_sqrdmlahScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqrdmlahVector : Forms.VectorArithmetic.SqrdmlahVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmlahVector.geometry x).map toLaneShape =
      VectorArithSatMulHighAcc.SqrdmlahVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmlahVector.geometry
      VectorArithSatMulHighAcc.SqrdmlahVector.geometry
    split
    · rfl
    · rw [← layout_eq x.size (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        x.size (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqrdmlahVector.gatedExec.prog x =
      VectorArithSatMulHighAcc.SqrdmlahVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmlahVector.gatedExec,
      Forms.VectorArithmetic.SqrdmlahVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHighAcc.SqrdmlahVector.prog]
    refine congrArg (fun p => Prog.test _ p _) ?_; dsimp only
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmlahVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHighAcc_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlahVector.step_sqrdmlahVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlahVector.step_sqrdmlahVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqrdmlshScalar : Forms.VectorArithmetic.SqrdmlshScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmlshScalar.geometry x).map toLaneShape =
      VectorArithSatMulHighAcc.SqrdmlshScalar.geometry ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmlshScalar.geometry
      VectorArithSatMulHighAcc.SqrdmlshScalar.geometry
    split <;> simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqrdmlshScalar.gatedExec.prog x =
      VectorArithSatMulHighAcc.SqrdmlshScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmlshScalar.gatedExec,
      Forms.VectorArithmetic.SqrdmlshScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHighAcc.SqrdmlshScalar.prog]
    refine congrArg (fun p => Prog.test _ p _) ?_; dsimp only
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmlshScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHighAcc_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlshScalar.step_sqrdmlshScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlshScalar.step_sqrdmlshScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqrdmlshVector : Forms.VectorArithmetic.SqrdmlshVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrdmlshVector.geometry x).map toLaneShape =
      VectorArithSatMulHighAcc.SqrdmlshVector.geometry ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqrdmlshVector.geometry
      VectorArithSatMulHighAcc.SqrdmlshVector.geometry
    split
    · rfl
    · rw [← layout_eq x.size (x.q == 1#1)]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        x.size (x.q == 1#1) with
      | none => rfl
      | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqrdmlshVector.gatedExec.prog x =
      VectorArithSatMulHighAcc.SqrdmlshVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmlshVector.gatedExec,
      Forms.VectorArithmetic.SqrdmlshVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
      VectorArithSatMulHighAcc.SqrdmlshVector.prog]
    refine congrArg (fun p => Prog.test _ p _) ?_; dsimp only
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrdmlshVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => mulHighAcc_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlshVector.step_sqrdmlshVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMulHighAcc.SqrdmlshVector.step_sqrdmlshVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatB3

