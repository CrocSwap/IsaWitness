/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatIdx: `FormData.Step` for 8 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatIdx
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqdmulhElementScalar :
        Forms.VectorArithmetic.SqdmulhElementScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmulhElementScalar.exec.prog x =
      VectorArithSatIndexedHighA.SqdmulhElementScalar.prog ⟨x.size, x.l, x.m, x.rm, x.h, x.rn,
        x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmulhElementScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatIndexedHighA.SqdmulhElementScalar.prog]
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatIndexedHighA.SqdmulhElementScalar.step_sqdmulhElementScalar x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatIndexedHighA.SqdmulhElementScalar.step_sqdmulhElementScalar x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhElementScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd

public theorem step_SqdmulhElementVector :
        Forms.VectorArithmetic.SqdmulhElementVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmulhElementVector.exec.prog x =
      VectorArithSatIndexedHighA.SqdmulhElementVector.prog ⟨x.q, x.size, x.l, x.m, x.rm, x.h,
        x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmulhElementVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatIndexedHighA.SqdmulhElementVector.prog]
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatIndexedHighA.SqdmulhElementVector.step_sqdmulhElementVector x.q x.size
        x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatIndexedHighA.SqdmulhElementVector.step_sqdmulhElementVector x.q x.size
        x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmulhElementVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_SqrdmulhElementScalar :
        Forms.VectorArithmetic.SqrdmulhElementScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqrdmulhElementScalar.exec.prog x =
      VectorArithSatIndexedHighA.SqrdmulhElementScalar.prog ⟨x.size, x.l, x.m, x.rm, x.h, x.rn,
        x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmulhElementScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatIndexedHighA.SqrdmulhElementScalar.prog]
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatIndexedHighA.SqrdmulhElementScalar.step_sqrdmulhElementScalar x.size
        x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatIndexedHighA.SqrdmulhElementScalar.step_sqrdmulhElementScalar x.size
        x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhElementScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd

public theorem step_SqrdmulhElementVector :
        Forms.VectorArithmetic.SqrdmulhElementVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmulhElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqrdmulhElementVector.exec.prog x =
      VectorArithSatIndexedHighA.SqrdmulhElementVector.prog ⟨x.q, x.size, x.l, x.m, x.rm, x.h,
        x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrdmulhElementVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatIndexedHighA.SqrdmulhElementVector.prog]
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHigh_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatIndexedHighA.SqrdmulhElementVector.step_sqrdmulhElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatIndexedHighA.SqrdmulhElementVector.step_sqrdmulhElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmulhElementVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_SqrdmlahElementScalar :
        Forms.VectorArithmetic.SqrdmlahElementScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : ∀ bti, Forms.VectorArithmetic.SqrdmlahElementScalar.body bti x =
      VectorArithSatIndexedHighB.SqrdmlahElementScalar.body bti ⟨x.size, x.l, x.m, x.rm, x.h,
        x.rn, x.rd⟩ := fun bti => by
    unfold Forms.VectorArithmetic.SqrdmlahElementScalar.body
        VectorArithSatIndexedHighB.SqrdmlahElementScalar.body
      Forms.VectorArithmetic.SqrdmlahElementScalar.exec
      Forms.VectorArithmetic.SaturatingResult.guardedExec
        VectorArithSatIndexedHighB.SqrdmlahElementScalar.prog
    refine congrArg (fun p => Prog.test _ (IsaWitness.Std.BtiStep.bumps _
        (IsaWitness.Std.EodCases.eodW bti p)) _) ?_
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    have h := VectorArithSatIndexedHighB.SqrdmlahElementScalar.step_sqrdmlahElementScalar
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
    change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlahElementScalar.body false x))).run s
    rw [hp false]; exact h
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hbti : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      have h := VectorArithSatIndexedHighB.SqrdmlahElementScalar.step_sqrdmlahElementScalar
        x.size x.l x.m x.rm x.h x.rn x.rd
        (Forms.VectorArithmetic.SqrdmlahElementScalar.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
      change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlahElementScalar.body true x))).run s
      rw [hp true]; exact h
    · cases hc

public theorem step_SqrdmlahElementVector :
        Forms.VectorArithmetic.SqrdmlahElementVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlahElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : ∀ bti, Forms.VectorArithmetic.SqrdmlahElementVector.body bti x =
      VectorArithSatIndexedHighB.SqrdmlahElementVector.body bti ⟨x.q, x.size, x.l, x.m, x.rm,
        x.h, x.rn, x.rd⟩ := fun bti => by
    unfold Forms.VectorArithmetic.SqrdmlahElementVector.body
        VectorArithSatIndexedHighB.SqrdmlahElementVector.body
      Forms.VectorArithmetic.SqrdmlahElementVector.exec
      Forms.VectorArithmetic.SaturatingResult.guardedExec
        VectorArithSatIndexedHighB.SqrdmlahElementVector.prog
    refine congrArg (fun p => Prog.test _ (IsaWitness.Std.BtiStep.bumps _
        (IsaWitness.Std.EodCases.eodW bti p)) _) ?_
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    have h := VectorArithSatIndexedHighB.SqrdmlahElementVector.step_sqrdmlahElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
    change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlahElementVector.body false x))).run s
    rw [hp false]; exact h
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hbti : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      have h := VectorArithSatIndexedHighB.SqrdmlahElementVector.step_sqrdmlahElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
        (Forms.VectorArithmetic.SqrdmlahElementVector.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
      change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlahElementVector.body true x))).run s
      rw [hp true]; exact h
    · cases hc

public theorem step_SqrdmlshElementScalar :
        Forms.VectorArithmetic.SqrdmlshElementScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : ∀ bti, Forms.VectorArithmetic.SqrdmlshElementScalar.body bti x =
      VectorArithSatIndexedHighB.SqrdmlshElementScalar.body bti ⟨x.size, x.l, x.m, x.rm, x.h,
        x.rn, x.rd⟩ := fun bti => by
    unfold Forms.VectorArithmetic.SqrdmlshElementScalar.body
        VectorArithSatIndexedHighB.SqrdmlshElementScalar.body
      Forms.VectorArithmetic.SqrdmlshElementScalar.exec
      Forms.VectorArithmetic.SaturatingResult.guardedExec
        VectorArithSatIndexedHighB.SqrdmlshElementScalar.prog
    refine congrArg (fun p => Prog.test _ (IsaWitness.Std.BtiStep.bumps _
        (IsaWitness.Std.EodCases.eodW bti p)) _) ?_
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    have h := VectorArithSatIndexedHighB.SqrdmlshElementScalar.step_sqrdmlshElementScalar
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
    change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlshElementScalar.body false x))).run s
    rw [hp false]; exact h
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hbti : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      have h := VectorArithSatIndexedHighB.SqrdmlshElementScalar.step_sqrdmlshElementScalar
        x.size x.l x.m x.rm x.h x.rn x.rd
        (Forms.VectorArithmetic.SqrdmlshElementScalar.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
      change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlshElementScalar.body true x))).run s
      rw [hp true]; exact h
    · cases hc

public theorem step_SqrdmlshElementVector :
        Forms.VectorArithmetic.SqrdmlshElementVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrdmlshElementVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : ∀ bti, Forms.VectorArithmetic.SqrdmlshElementVector.body bti x =
      VectorArithSatIndexedHighB.SqrdmlshElementVector.body bti ⟨x.q, x.size, x.l, x.m, x.rm,
        x.h, x.rn, x.rd⟩ := fun bti => by
    unfold Forms.VectorArithmetic.SqrdmlshElementVector.body
        VectorArithSatIndexedHighB.SqrdmlshElementVector.body
      Forms.VectorArithmetic.SqrdmlshElementVector.exec
      Forms.VectorArithmetic.SaturatingResult.guardedExec
        VectorArithSatIndexedHighB.SqrdmlshElementVector.prog
    refine congrArg (fun p => Prog.test _ (IsaWitness.Std.BtiStep.bumps _
        (IsaWitness.Std.EodCases.eodW bti p)) _) ?_
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => indexedMulHighAcc_value_eq _ _ _ _ _ _ r)
    · rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hbti : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    have h := VectorArithSatIndexedHighB.SqrdmlshElementVector.step_sqrdmlshElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
    change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlshElementVector.body false x))).run s
    rw [hp false]; exact h
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hbti : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      have h := VectorArithSatIndexedHighB.SqrdmlshElementVector.step_sqrdmlshElementVector x.q
        x.size x.l x.m x.rm x.h x.rn x.rd
        (Forms.VectorArithmetic.SqrdmlshElementVector.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
      change _ = (Prog.setRegs _ _ (IsaWitness.Std.BtiStep.bumps []
        (Forms.VectorArithmetic.SqrdmlshElementVector.body true x))).run s
      rw [hp true]; exact h
    · cases hc

end IsaWitness.Release.FormsStep.VectorArithSatIdx

