/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2

/-! # Release.FormsStep.VectorArithSatNarrow2: `FormData.Step` for 5 SatNarrow forms (D1082) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatNarrow2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

public theorem step_SqshrnScalar : Forms.VectorArithmetic.SqshrnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshrnScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnA.SqshrnScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqshrnScalar.selected
        VectorArithSatNarrowShrnA.SqshrnScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.SqshrnScalar.exec.prog x =
      VectorArithSatNarrowShrnA.SqshrnScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshrnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnA.SqshrnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshrnScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrnScalar.step_sqshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrnScalar.step_sqshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SqshrnVector : Forms.VectorArithmetic.SqshrnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.encode,
        Forms.VectorArithmetic.SqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.encode,
        Forms.VectorArithmetic.SqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.encode,
        Forms.VectorArithmetic.SqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.encode,
        Forms.VectorArithmetic.SqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.encode,
        Forms.VectorArithmetic.SqshrnVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshrnVector.selected x.immh x.q).map toNarrowGeom =
      VectorArithSatNarrowShrnA.SqshrnVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshrnVector.selected
        VectorArithSatNarrowShrnA.SqshrnVector.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
        VectorArithSatNarrowShrnA.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatNarrowShrnA.hiSize x.immh) false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatNarrowShrnA.hiSize x.immh) false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqshrnVector.exec.prog x =
      VectorArithSatNarrowShrnA.SqshrnVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshrnVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnA.SqshrnVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshrnVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrnVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrnVector.step_sqshrnVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrnVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrnVector.step_sqshrnVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrnVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_SqrshrnScalar : Forms.VectorArithmetic.SqrshrnScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqrshrnScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnA.SqrshrnScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqrshrnScalar.selected
        VectorArithSatNarrowShrnA.SqrshrnScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.SqrshrnScalar.exec.prog x =
      VectorArithSatNarrowShrnA.SqrshrnScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqrshrnScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnA.SqrshrnScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqrshrnScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnA.SqrshrnScalar.step_sqrshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnA.SqrshrnScalar.step_sqrshrnScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqrshrnScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SqshrunScalar : Forms.VectorArithmetic.SqshrunScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshrunScalar.selected x.immh).map toNarrowGeom =
      VectorArithSatNarrowShrnA.SqshrunScalar.selected x.immh := by
    unfold Forms.VectorArithmetic.SqshrunScalar.selected
        VectorArithSatNarrowShrnA.SqshrunScalar.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      rfl
  have hp : Forms.VectorArithmetic.SqshrunScalar.exec.prog x =
      VectorArithSatNarrowShrnA.SqshrunScalar.prog ⟨x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshrunScalar.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnA.SqshrunScalar.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshrunScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shiftUnsigned_value_eq g _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrunScalar.step_sqshrunScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrunScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrunScalar.step_sqshrunScalar x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrunScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SqshrunVector : Forms.VectorArithmetic.SqshrunVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.encode,
        Forms.VectorArithmetic.SqshrunVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.encode,
        Forms.VectorArithmetic.SqshrunVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.encode,
        Forms.VectorArithmetic.SqshrunVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.encode,
        Forms.VectorArithmetic.SqshrunVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqshrunVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.encode,
        Forms.VectorArithmetic.SqshrunVector.Raw.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hg : (Forms.VectorArithmetic.SqshrunVector.selected x.immh x.q).map toNarrowGeom =
      VectorArithSatNarrowShrnA.SqshrunVector.selected x.immh x.q := by
    unfold Forms.VectorArithmetic.SqshrunVector.selected
        VectorArithSatNarrowShrnA.SqshrunVector.selected
    by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) = true := hcond
      simp only [hcond, hcond', ↓reduceIte]; rfl
    · have hcond' : (x.immh == 0#4 || Forms.VectorArithmetic.SaturatingNarrowForms.hiSize
        x.immh == 3#2) ≠ true := hcond
      simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
      have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
        VectorArithSatNarrowShrnA.hiSize x.immh := rfl
      rw [hhi, ← layout_eq (VectorArithSatNarrowShrnA.hiSize x.immh) false]
      cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
        (VectorArithSatNarrowShrnA.hiSize x.immh) false with
      | none => rfl
      | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
  have hp : Forms.VectorArithmetic.SqshrunVector.exec.prog x =
      VectorArithSatNarrowShrnA.SqshrunVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
    dsimp only [Forms.VectorArithmetic.SqshrunVector.exec,
      Forms.VectorArithmetic.SaturatingResult.guardedExec,
        VectorArithSatNarrowShrnA.SqshrunVector.prog]
    rw [← hg]
    cases h : Forms.VectorArithmetic.SqshrunVector.selected x.immh x.q with
    | none => rfl
    | some g =>
      simp only [Option.map]
      exact satProg_eq _ _ (fun r => shiftUnsigned_value_eq g _ _ _ _ r)
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqshrunVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrunVector.step_sqshrunVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrunVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [caseOn_eq hp]
    exact VectorArithSatNarrowShrnA.SqshrunVector.step_sqshrunVector x.q x.immh x.immb x.rn x.rd
      (Forms.VectorArithmetic.SqshrunVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

end IsaWitness.Release.FormsStep.VectorArithSatNarrow2

