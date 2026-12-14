/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithMulKit

/-! # Release.FormsStep.VectorArithMulVec:
    `FormData.Step` for 4 VectorArithmetic MulVec forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithMulVec
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithMulKit


public theorem step_MulVector : Forms.VectorArithmetic.MulVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MulVector.exec.prog x =
      VectorArithMulVec.mulProg x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.byte false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.half false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.word false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.byte true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.half true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecIntValue_eq (.word true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulVec.step_mul_vec x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulVec.step_mul_vec x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_PmulVector : Forms.VectorArithmetic.PmulVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.PmulVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.PmulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.PmulVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.PmulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.PmulVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.PmulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.PmulVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.PmulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.PmulVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.PmulVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.PmulVector.exec.prog x =
      VectorArithMulVec.pmulProg x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecPolyValue_eq false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulVecPolyValue_eq true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · rfl
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulVec.step_pmul x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulVec.step_pmul x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_MlaVector : Forms.VectorArithmetic.MlaVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MlaVector.exec.prog x =
      VectorArithMulVec.mlaProg false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.byte false) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.half false) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.word false) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.byte true) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.half true) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.word true) false ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulVec.step_mla_vec x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulVec.step_mla_vec x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_MlsVector : Forms.VectorArithmetic.MlsVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MlsVector.exec.prog x =
      VectorArithMulVec.mlaProg true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.byte false) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.half false) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.word false) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.byte true) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.half true) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaVecValue_eq (.word true) true ⟨rd.toNat, rd.isLt⟩
          ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulVec.step_mls_vec x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulVec.step_mls_vec x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd


end IsaWitness.Release.FormsStep.VectorArithMulVec
