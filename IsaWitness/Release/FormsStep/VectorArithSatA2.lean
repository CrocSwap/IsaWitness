/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit

/-! # Release.FormsStep.VectorArithSatA2: `FormData.Step` for 8 VectorArithmetic Sat forms
      (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatA2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit

public theorem step_SuqaddScalar : Forms.VectorArithmetic.SuqaddScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SuqaddScalar.geometry x).map toLaneShape =
      VectorArithSatMixedAdd.SuqaddScalar.geometry ⟨x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SuqaddScalar.geometry VectorArithSatMixedAdd.SuqaddScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SuqaddScalar.exec.prog x =
      VectorArithSatMixedAdd.SuqaddScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SuqaddScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMixedAdd.SuqaddScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SuqaddScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satMixedAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMixedAdd.SuqaddScalar.step_suqaddScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SuqaddScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMixedAdd.SuqaddScalar.step_suqaddScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SuqaddScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_SuqaddVector : Forms.VectorArithmetic.SuqaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SuqaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SuqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SuqaddVector.geometry x).map toLaneShape =
      VectorArithSatMixedAdd.SuqaddVector.geometry ⟨x.q, x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SuqaddVector.geometry VectorArithSatMixedAdd.SuqaddVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SuqaddVector.exec.prog x =
      VectorArithSatMixedAdd.SuqaddVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SuqaddVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMixedAdd.SuqaddVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SuqaddVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satMixedAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMixedAdd.SuqaddVector.step_suqaddVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SuqaddVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMixedAdd.SuqaddVector.step_suqaddVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SuqaddVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_UsqaddScalar : Forms.VectorArithmetic.UsqaddScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UsqaddScalar.geometry x).map toLaneShape =
      VectorArithSatMixedAdd.UsqaddScalar.geometry ⟨x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UsqaddScalar.geometry VectorArithSatMixedAdd.UsqaddScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.UsqaddScalar.exec.prog x =
      VectorArithSatMixedAdd.UsqaddScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UsqaddScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMixedAdd.UsqaddScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UsqaddScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satMixedAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMixedAdd.UsqaddScalar.step_usqaddScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.UsqaddScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMixedAdd.UsqaddScalar.step_usqaddScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.UsqaddScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_UsqaddVector : Forms.VectorArithmetic.UsqaddVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UsqaddVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UsqaddVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UsqaddVector.geometry x).map toLaneShape =
      VectorArithSatMixedAdd.UsqaddVector.geometry ⟨x.q, x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.UsqaddVector.geometry VectorArithSatMixedAdd.UsqaddVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UsqaddVector.exec.prog x =
      VectorArithSatMixedAdd.UsqaddVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UsqaddVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatMixedAdd.UsqaddVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UsqaddVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satMixedAdd_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatMixedAdd.UsqaddVector.step_usqaddVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.UsqaddVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatMixedAdd.UsqaddVector.step_usqaddVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.UsqaddVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_SqabsScalar : Forms.VectorArithmetic.SqabsScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqabsScalar.geometry x).map toLaneShape =
      VectorArithSatNegAbs.SqabsScalar.geometry ⟨x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqabsScalar.geometry VectorArithSatNegAbs.SqabsScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqabsScalar.exec.prog x =
      VectorArithSatNegAbs.SqabsScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqabsScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNegAbs.SqabsScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqabsScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satNegAbs_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNegAbs.SqabsScalar.step_sqabsScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqabsScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNegAbs.SqabsScalar.step_sqabsScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqabsScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_SqabsVector : Forms.VectorArithmetic.SqabsVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqabsVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqabsVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqabsVector.geometry x).map toLaneShape =
      VectorArithSatNegAbs.SqabsVector.geometry ⟨x.q, x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqabsVector.geometry VectorArithSatNegAbs.SqabsVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqabsVector.exec.prog x =
      VectorArithSatNegAbs.SqabsVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqabsVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNegAbs.SqabsVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqabsVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satNegAbs_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNegAbs.SqabsVector.step_sqabsVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqabsVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNegAbs.SqabsVector.step_sqabsVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqabsVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_SqnegScalar : Forms.VectorArithmetic.SqnegScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqnegScalar.geometry x).map toLaneShape =
      VectorArithSatNegAbs.SqnegScalar.geometry ⟨x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqnegScalar.geometry VectorArithSatNegAbs.SqnegScalar.geometry
    simp only [Option.map, laneShape_scalar_eq]
  have hp : Forms.VectorArithmetic.SqnegScalar.exec.prog x =
      VectorArithSatNegAbs.SqnegScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqnegScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNegAbs.SqnegScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqnegScalar.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satNegAbs_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNegAbs.SqnegScalar.step_sqnegScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqnegScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNegAbs.SqnegScalar.step_sqnegScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqnegScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_SqnegVector : Forms.VectorArithmetic.SqnegVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqnegVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqnegVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqnegVector.geometry x).map toLaneShape =
      VectorArithSatNegAbs.SqnegVector.geometry ⟨x.q, x.size, x.rn, x.rd⟩ := by
    unfold Forms.VectorArithmetic.SqnegVector.geometry VectorArithSatNegAbs.SqnegVector.geometry
    rw [← layout_eq x.size (x.q == 1#1)]
    cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
      x.size (x.q == 1#1) with
    | none => rfl
    | some l => simp only [Option.map, laneShape_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqnegVector.exec.prog x =
      VectorArithSatNegAbs.SqnegVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqnegVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNegAbs.SqnegVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqnegVector.geometry x with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => satNegAbs_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNegAbs.SqnegVector.step_sqnegVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqnegVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNegAbs.SqnegVector.step_sqnegVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqnegVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatA2

