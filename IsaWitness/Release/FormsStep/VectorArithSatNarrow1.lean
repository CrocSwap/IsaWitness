/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatNarrow1: `FormData.Step` for 6 SatNarrow forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatNarrow1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqxtnScalar : Forms.VectorArithmetic.SqxtnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqxtnScalar.selected x.size).map toNarrowGeom =
      VectorArithSatNarrowXtn.SqxtnScalar.selected x.size := by
    unfold Forms.VectorArithmetic.SqxtnScalar.selected VectorArithSatNarrowXtn.SqxtnScalar.selected
    split <;> simp only [Option.map, narrowGeom_scalar_eq]
  have hp : Forms.VectorArithmetic.SqxtnScalar.exec.prog x =
      VectorArithSatNarrowXtn.SqxtnScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqxtnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNarrowXtn.SqxtnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqxtnScalar.selected x.size with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extract_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.SqxtnScalar.step_sqxtnScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.SqxtnScalar.step_sqxtnScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_SqxtnVector : Forms.VectorArithmetic.SqxtnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqxtnVector.selected x.size x.q).map toNarrowGeom =
      VectorArithSatNarrowXtn.SqxtnVector.selected x.size x.q := by
    unfold Forms.VectorArithmetic.SqxtnVector.selected VectorArithSatNarrowXtn.SqxtnVector.selected
    split
    · rfl
    · rw [← layout_eq x.size false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding x.size false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqxtnVector.exec.prog x =
      VectorArithSatNarrowXtn.SqxtnVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqxtnVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNarrowXtn.SqxtnVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqxtnVector.selected x.size x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extract_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.SqxtnVector.step_sqxtnVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtnVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.SqxtnVector.step_sqxtnVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtnVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_SqxtunScalar : Forms.VectorArithmetic.SqxtunScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqxtunScalar.selected x.size).map toNarrowGeom =
      VectorArithSatNarrowXtn.SqxtunScalar.selected x.size := by
    unfold Forms.VectorArithmetic.SqxtunScalar.selected
        VectorArithSatNarrowXtn.SqxtunScalar.selected
    split <;> simp only [Option.map, narrowGeom_scalar_eq]
  have hp : Forms.VectorArithmetic.SqxtunScalar.exec.prog x =
      VectorArithSatNarrowXtn.SqxtunScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqxtunScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowXtn.SqxtunScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqxtunScalar.selected x.size with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extractUnsigned_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.SqxtunScalar.step_sqxtunScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtunScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.SqxtunScalar.step_sqxtunScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtunScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_SqxtunVector : Forms.VectorArithmetic.SqxtunVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqxtunVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqxtunVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqxtunVector.selected x.size x.q).map toNarrowGeom =
      VectorArithSatNarrowXtn.SqxtunVector.selected x.size x.q := by
    unfold Forms.VectorArithmetic.SqxtunVector.selected
        VectorArithSatNarrowXtn.SqxtunVector.selected
    split
    · rfl
    · rw [← layout_eq x.size false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding x.size false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqxtunVector.exec.prog x =
      VectorArithSatNarrowXtn.SqxtunVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqxtunVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowXtn.SqxtunVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqxtunVector.selected x.size x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extractUnsigned_value_eq g _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.SqxtunVector.step_sqxtunVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtunVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.SqxtunVector.step_sqxtunVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.SqxtunVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

public theorem step_UqxtnScalar : Forms.VectorArithmetic.UqxtnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnScalar.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqxtnScalar.selected x.size).map toNarrowGeom =
      VectorArithSatNarrowXtn.UqxtnScalar.selected x.size := by
    unfold Forms.VectorArithmetic.UqxtnScalar.selected VectorArithSatNarrowXtn.UqxtnScalar.selected
    split <;> simp only [Option.map, narrowGeom_scalar_eq]
  have hp : Forms.VectorArithmetic.UqxtnScalar.exec.prog x =
      VectorArithSatNarrowXtn.UqxtnScalar.prog ⟨x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqxtnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNarrowXtn.UqxtnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqxtnScalar.selected x.size with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extract_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.UqxtnScalar.step_uqxtnScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.UqxtnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.UqxtnScalar.step_uqxtnScalar x.size x.rn x.rd
      (Forms.VectorArithmetic.UqxtnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hsize hrn hrd

public theorem step_UqxtnVector : Forms.VectorArithmetic.UqxtnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnVector.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqxtnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqxtnVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqxtnVector.selected x.size x.q).map toNarrowGeom =
      VectorArithSatNarrowXtn.UqxtnVector.selected x.size x.q := by
    unfold Forms.VectorArithmetic.UqxtnVector.selected VectorArithSatNarrowXtn.UqxtnVector.selected
    split
    · rfl
    · rw [← layout_eq x.size false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding x.size false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqxtnVector.exec.prog x =
      VectorArithSatNarrowXtn.UqxtnVector.prog ⟨x.q, x.size, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqxtnVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec, VectorArithSatNarrowXtn.UqxtnVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqxtnVector.selected x.size x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => extract_value_eq g _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowXtn.UqxtnVector.step_uqxtnVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.UqxtnVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowXtn.UqxtnVector.step_uqxtnVector x.q x.size x.rn x.rd
      (Forms.VectorArithmetic.UqxtnVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hsize hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatNarrow1

