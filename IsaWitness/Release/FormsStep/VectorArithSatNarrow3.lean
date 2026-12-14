/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatNarrow3: `FormData.Step` for 4 SatNarrow forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatNarrow3
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqrshrunScalar : Forms.VectorArithmetic.SqrshrunScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrshrunScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnB.SqrshrunScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqrshrunScalar.selected
        VectorArithSatNarrowShrnB.SqrshrunScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.SqrshrunScalar.exec.prog x =
      VectorArithSatNarrowShrnB.SqrshrunScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrshrunScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnB.SqrshrunScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrshrunScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shiftUnsigned_value_eq g _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnB.SqrshrunScalar.step_sqrshrunScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnB.SqrshrunScalar.step_sqrshrunScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqrshrunScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_UqshrnScalar : Forms.VectorArithmetic.UqshrnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshrnScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnB.UqshrnScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.UqshrnScalar.selected
        VectorArithSatNarrowShrnB.UqshrnScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.UqshrnScalar.exec.prog x =
      VectorArithSatNarrowShrnB.UqshrnScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshrnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnB.UqshrnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshrnScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnB.UqshrnScalar.step_uqshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshrnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnB.UqshrnScalar.step_uqshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshrnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_UqshrnVector : Forms.VectorArithmetic.UqshrnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.encode,
        Forms.VectorArithmetic.UqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.encode,
        Forms.VectorArithmetic.UqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.encode,
        Forms.VectorArithmetic.UqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.encode,
        Forms.VectorArithmetic.UqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqshrnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.encode,
        Forms.VectorArithmetic.UqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqshrnVector.selected x.immh x.q).map toNarrowGeom =
      VectorArithSatNarrowShrnB.UqshrnVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.UqshrnVector.selected
        VectorArithSatNarrowShrnB.UqshrnVector.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
        VectorArithSatNarrowShrnB.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatNarrowShrnB.hiSize x.immh) false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatNarrowShrnB.hiSize x.immh) false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.UqshrnVector.exec.prog x =
      VectorArithSatNarrowShrnB.UqshrnVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqshrnVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnB.UqshrnVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqshrnVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqshrnVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnB.UqshrnVector.step_uqshrnVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshrnVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnB.UqshrnVector.step_uqshrnVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqshrnVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_UqrshrnScalar : Forms.VectorArithmetic.UqrshrnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.UqrshrnScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnB.UqrshrnScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.UqrshrnScalar.selected
        VectorArithSatNarrowShrnB.UqrshrnScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.UqrshrnScalar.exec.prog x =
      VectorArithSatNarrowShrnB.UqrshrnScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.UqrshrnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnB.UqrshrnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.UqrshrnScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnB.UqrshrnScalar.step_uqrshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnB.UqrshrnScalar.step_uqrshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.UqrshrnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

end IsaWitness.Release.FormsStep.VectorArithSatNarrow3

