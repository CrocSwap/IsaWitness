/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatLong2: `FormData.Step` for 6 Sat forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatLong2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqdmullIndexedScalar :
        Forms.VectorArithmetic.SqdmullIndexedScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmullIndexedScalar.exec.prog x =
      VectorArithSatLongElt.SqdmullIndexedScalar.prog ⟨x.size, x.l, x.m, x.rm, x.h, x.rn, x.rd⟩
        := by
    dsimp only [Forms.VectorArithmetic.SqdmullIndexedScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmullIndexedScalar.prog]
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulIndexed_value_eq _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulIndexed_value_eq _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmullIndexedScalar.step_sqdmullIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmullIndexedScalar.step_sqdmullIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmullIndexedScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd

public theorem step_SqdmullIndexedVector :
        Forms.VectorArithmetic.SqdmullIndexedVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmullIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmullIndexedVector.exec.prog x =
      VectorArithSatLongElt.SqdmullIndexedVector.prog ⟨x.q, x.size, x.l, x.m, x.rm, x.h, x.rn,
        x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmullIndexedVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmullIndexedVector.prog]
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulIndexed_value_eq _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulIndexed_value_eq _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmullIndexedVector.step_sqdmullIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmullIndexedVector.step_sqdmullIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmullIndexedVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_SqdmlalIndexedScalar :
        Forms.VectorArithmetic.SqdmlalIndexedScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlalIndexedScalar.exec.prog x =
      VectorArithSatLongElt.SqdmlalIndexedScalar.prog ⟨x.size, x.l, x.m, x.rm, x.h, x.rn, x.rd⟩
        := by
    dsimp only [Forms.VectorArithmetic.SqdmlalIndexedScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmlalIndexedScalar.prog]
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmlalIndexedScalar.step_sqdmlalIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmlalIndexedScalar.step_sqdmlalIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalIndexedScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd

public theorem step_SqdmlalIndexedVector :
        Forms.VectorArithmetic.SqdmlalIndexedVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlalIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlalIndexedVector.exec.prog x =
      VectorArithSatLongElt.SqdmlalIndexedVector.prog ⟨x.q, x.size, x.l, x.m, x.rm, x.h, x.rn,
        x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlalIndexedVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmlalIndexedVector.prog]
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmlalIndexedVector.step_sqdmlalIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmlalIndexedVector.step_sqdmlalIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlalIndexedVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

public theorem step_SqdmlslIndexedScalar :
        Forms.VectorArithmetic.SqdmlslIndexedScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlslIndexedScalar.exec.prog x =
      VectorArithSatLongElt.SqdmlslIndexedScalar.prog ⟨x.size, x.l, x.m, x.rm, x.h, x.rn, x.rd⟩
        := by
    dsimp only [Forms.VectorArithmetic.SqdmlslIndexedScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmlslIndexedScalar.prog]
    rcases x with ⟨size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmlslIndexedScalar.step_sqdmlslIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmlslIndexedScalar.step_sqdmlslIndexedScalar x.size x.l x.m
        x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslIndexedScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hl hm hrm hh hrn hrd

public theorem step_SqdmlslIndexedVector :
        Forms.VectorArithmetic.SqdmlslIndexedVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hl : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 21 1 = x.l := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 20 1 = x.m := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 16 4 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 11 1 = x.h := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqdmlslIndexedVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SqdmlslIndexedVector.exec.prog x =
      VectorArithSatLongElt.SqdmlslIndexedVector.prog ⟨x.q, x.size, x.l, x.m, x.rm, x.h, x.rn,
        x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqdmlslIndexedVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatLongElt.SqdmlslIndexedVector.prog]
    rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · exact satProg_eq _ _ (fun r => longMulAccIndexed_value_eq _ _ _ _ _ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatLongElt.SqdmlslIndexedVector.step_sqdmlslIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatLongElt.SqdmlslIndexedVector.step_sqdmlslIndexedVector x.q x.size x.l
        x.m x.rm x.h x.rn x.rd
      (Forms.VectorArithmetic.SqdmlslIndexedVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hl hm hrm hh hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatLong2

