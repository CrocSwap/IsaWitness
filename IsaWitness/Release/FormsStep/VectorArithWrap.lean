/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithWrap:
    `FormData.Step` for 8 VectorArithmetic Wrap forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithWrap
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit


public theorem step_AbsScalar : Forms.VectorArithmetic.AbsScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AbsScalar.exec.prog x =
      VectorArithWrap.unaryProg true false x.size 0#1
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨size, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq .scalar false ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_absScalar x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_absScalar x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_AbsVector : Forms.VectorArithmetic.AbsVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AbsVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AbsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AbsVector.exec.prog x =
      VectorArithWrap.unaryProg false false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.byte false)) false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.half false)) false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.word false)) false ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.byte true)) false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.half true)) false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.word true)) false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.doubleword)) false ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_absVector x.q x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_absVector x.q x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_NegScalar : Forms.VectorArithmetic.NegScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.NegScalar.exec.prog x =
      VectorArithWrap.unaryProg true true x.size 0#1
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨size, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq .scalar true ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_negScalar x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_negScalar x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_NegVector : Forms.VectorArithmetic.NegVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.NegVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.NegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.NegVector.exec.prog x =
      VectorArithWrap.unaryProg false true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.byte false)) true ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.half false)) true ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.word false)) true ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.byte true)) true ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.half true)) true ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.word true)) true ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => unaryValue_eq (.vector (.doubleword)) true ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_negVector x.q x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_negVector x.q x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_AddScalar : Forms.VectorArithmetic.AddScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AddScalar.exec.prog x =
      VectorArithWrap.binaryProg true false x.size 0#1
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq .scalar false ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_addScalar x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_addScalar x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_AddVector : Forms.VectorArithmetic.AddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AddVector.exec.prog x =
      VectorArithWrap.binaryProg false false x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.byte false)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.half false)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.word false)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.byte true)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.half true)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.word true)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.doubleword)) false ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_addVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_addVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd

public theorem step_SubScalar : Forms.VectorArithmetic.SubScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubScalar.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SubScalar.exec.prog x =
      VectorArithWrap.binaryProg true true x.size 0#1
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨size, rm, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq .scalar true ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_subScalar x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_subScalar x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrm hrn hrd

public theorem step_SubVector : Forms.VectorArithmetic.SubVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubVector.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SubVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SubVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SubVector.exec.prog x =
      VectorArithWrap.binaryProg false true x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.byte false)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.half false)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.word false)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.byte true)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.half true)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.word true)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => binaryValue_eq (.vector (.doubleword)) true ⟨rn.toNat, rn.isLt⟩
          ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithWrap.step_subVector x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithWrap.step_subVector x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd


end IsaWitness.Release.FormsStep.VectorArithWrap
