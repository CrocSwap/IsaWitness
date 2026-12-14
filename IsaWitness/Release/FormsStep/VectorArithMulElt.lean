/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithMulKit

/-! # Release.FormsStep.VectorArithMulElt:
    `FormData.Step` for 3 VectorArithmetic MulElt forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithMulElt
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithMulKit


public theorem step_MulElement : Forms.VectorArithmetic.MulElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MulElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MulElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MulElement.exec.prog x =
      VectorArithMulEltKernel.mulEltProg x.size x.q x.h x.l x.m x.rm
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulEltValue_eq (.half false) _ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulEltValue_eq (.word false) _ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulEltValue_eq (.half true) _ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mulEltValue_eq (.word true) _ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulElt.step_mul_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulElt.step_mul_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_MlaElement : Forms.VectorArithmetic.MlaElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlaElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlaElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MlaElement.exec.prog x =
      VectorArithMulEltKernel.mlaEltProg false x.size x.q x.h x.l x.m x.rm
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.half false) _ false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.word false) _ false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.half true) _ false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.word true) _ false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulElt.step_mla_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulElt.step_mla_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_MlsElement : Forms.VectorArithmetic.MlsElement.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.MlsElement.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.MlsElement.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.MlsElement.exec.prog x =
      VectorArithMulEltKernel.mlaEltProg true x.size x.q x.h x.l x.m x.rm
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.half false) _ true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.word false) _ true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.half true) _ true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => mlaEltValue_eq (.word true) _ true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithMulElt.step_mls_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithMulElt.step_mls_elt x.q
        x.size x.l x.m x.rm x.h x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd


end IsaWitness.Release.FormsStep.VectorArithMulElt
