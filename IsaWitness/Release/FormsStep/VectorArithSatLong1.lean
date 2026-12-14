/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatLong1: `FormData.Step` for 6 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatLong1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqdmullScalar : Forms.VectorArithmetic.SqdmullScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmullScalar.exec.prog x =
      VectorArithSatLongVec.SqdmullScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmullScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmullScalar.prog]
    rcases x with ⟨size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMul_value_eq _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMul_value_eq _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmullScalar.step_sqdmullScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmullScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmullScalar.step_sqdmullScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmullScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqdmullVector : Forms.VectorArithmetic.SqdmullVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmullVector.exec.prog x =
      VectorArithSatLongVec.SqdmullVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmullVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmullVector.prog]
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMul_value_eq _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMul_value_eq _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmullVector.step_sqdmullVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmullVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmullVector.step_sqdmullVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmullVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqdmlalScalar : Forms.VectorArithmetic.SqdmlalScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlalScalar.exec.prog x =
      VectorArithSatLongVec.SqdmlalScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlalScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmlalScalar.prog]
    rcases x with ⟨size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmlalScalar.step_sqdmlalScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmlalScalar.step_sqdmlalScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqdmlalVector : Forms.VectorArithmetic.SqdmlalVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlalVector.exec.prog x =
      VectorArithSatLongVec.SqdmlalVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlalVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmlalVector.prog]
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmlalVector.step_sqdmlalVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmlalVector.step_sqdmlalVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SqdmlslScalar : Forms.VectorArithmetic.SqdmlslScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlslScalar.exec.prog x =
      VectorArithSatLongVec.SqdmlslScalar.prog ⟨x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlslScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmlslScalar.prog]
    rcases x with ⟨size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmlslScalar.step_sqdmlslScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmlslScalar.step_sqdmlslScalar x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SqdmlslVector : Forms.VectorArithmetic.SqdmlslVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlslVector.exec.prog x =
      VectorArithSatLongVec.SqdmlslVector.prog ⟨x.q, x.size, x.rm, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlslVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatLongVec.SqdmlslVector.prog]
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAcc_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongVec.SqdmlslVector.step_sqdmlslVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongVec.SqdmlslVector.step_sqdmlslVector x.q x.size x.rm x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatLong1

