/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithHalving:
    `FormData.Step` for 7 VectorArithmetic Halving forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithHalving
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit


public theorem step_ShaddVector : Forms.VectorArithmetic.ShaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.ShaddVector.exec.prog x =
      VectorArithHalving.halvingAddProg false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.byte false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.half false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.word false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.byte true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.half true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.word true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_shaddVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_shaddVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UhaddVector : Forms.VectorArithmetic.UhaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.UhaddVector.exec.prog x =
      VectorArithHalving.halvingAddProg true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.byte false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.half false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.word false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.byte true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.half true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingAddValue_eq (.word true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_uhaddVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_uhaddVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_ShsubVector : Forms.VectorArithmetic.ShsubVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShsubVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShsubVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShsubVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShsubVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShsubVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.ShsubVector.exec.prog x =
      VectorArithHalving.halvingSubProg false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.byte false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.half false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.word false) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.byte true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.half true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.word true) false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_shsubVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_shsubVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UhsubVector : Forms.VectorArithmetic.UhsubVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhsubVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhsubVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhsubVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhsubVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UhsubVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UhsubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.UhsubVector.exec.prog x =
      VectorArithHalving.halvingSubProg true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.byte false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.half false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.word false) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.byte true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.half true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => halvingSubValue_eq (.word true) true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_uhsubVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_uhsubVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SrhaddVector : Forms.VectorArithmetic.SrhaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrhaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrhaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrhaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrhaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrhaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SrhaddVector.exec.prog x =
      VectorArithHalving.roundHalvingAddProg false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.byte false) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.half false) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.word false) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.byte true) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.half true) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.word true) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_srhaddVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_srhaddVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_UrhaddVector : Forms.VectorArithmetic.UrhaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrhaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrhaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrhaddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrhaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UrhaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UrhaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.UrhaddVector.exec.prog x =
      VectorArithHalving.roundHalvingAddProg true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.byte false) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.half false) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.word false) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.byte true) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.half true) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => roundHalvingAddValue_eq (.word true) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_urhaddVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_urhaddVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_AddpVector : Forms.VectorArithmetic.AddpVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AddpVector.exec.prog x =
      VectorArithHalving.addPairProg x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.byte false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.half false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.word false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.byte true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.half true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.word true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => addPairValue_eq (.doubleword) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithHalving.step_addpVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithHalving.step_addpVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd


end IsaWitness.Release.FormsStep.VectorArithHalving
