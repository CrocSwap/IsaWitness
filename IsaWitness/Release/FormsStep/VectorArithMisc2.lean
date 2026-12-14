/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithBasicKit

/-! # Release.FormsStep.VectorArithMisc2:
    `FormData.Step` for 4 VectorArithmetic Rbit + AddpScalar + Addv + Ushl forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithMisc2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit


public theorem step_Rbit : Forms.VectorArithmetic.Rbit.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rbit.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rbit.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rbit.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rbit.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Rbit.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Rbit.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Rbit.exec.prog x =
      VectorArithRbitAddp.rbitProg x.q ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, rn, rd⟩
    rcases bit1_cases q with rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => rbitValue_eq false ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => rbitValue_eq true ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithRbitAddp.step_rbit x.q x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithRbitAddp.step_rbit x.q x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrn hrd

public theorem step_AddpScalar : Forms.VectorArithmetic.AddpScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.AddpScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.AddpScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.AddpScalar.exec.prog x =
      VectorArithRbitAddp.addpScalarProg x.size
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨size, rn, rd⟩
    rcases bit2_cases size with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq .doubleword ⟨rn.toNat, rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithRbitAddp.step_addp_scalar x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithRbitAddp.step_addp_scalar x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_Addv : Forms.VectorArithmetic.Addv.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Addv.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Addv.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Addv.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Addv.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Addv.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Addv.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Addv.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Addv.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Addv.exec.prog x =
      VectorArithRbitAddp.addvProg x.size x.q ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨q, size, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq (.byte false) ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq (.half false) ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq (.byte true) ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq (.half true) ⟨rn.toNat, rn.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => reduceValue_eq (.word true) ⟨rn.toNat, rn.isLt⟩ r)
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithRbitAddp.step_addv x.q x.size x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithRbitAddp.step_addv x.q x.size x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_Ushl : Forms.VectorArithmetic.Ushl.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushl.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushl.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushl.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushl.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushl.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushl.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushl.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushl.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.Ushl.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.Ushl.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.Ushl.exec.prog x =
      VectorLogicalFmovUshl.ushlVecProg x.size x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩ := by
    rcases x with ⟨q, size, rm, rn, rd⟩
    rcases bit1_cases q with rfl | rfl <;>
      rcases bit2_cases size with rfl | rfl | rfl | rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.byte false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.half false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.word false) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · rfl
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.byte true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.half true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.word true) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
    · exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩
        (fun r => ushlValue_eq (.doubleword) ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogicalFmovUshl.step_ushl_vec x.q x.size x.rm x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogicalFmovUshl.step_ushl_vec x.q x.size x.rm x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrm hrn hrd


end IsaWitness.Release.FormsStep.VectorArithMisc2
