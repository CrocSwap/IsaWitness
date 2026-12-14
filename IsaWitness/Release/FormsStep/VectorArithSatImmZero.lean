/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithSatKit2
public import IsaWitness.ModelIface.Decode.Export.FormsStepVectorArithImmZero

/-! # Release.FormsStep.VectorArithSatImmZero:
    `FormData.Step` for 3 SatNarrow Vector forms with `immh = 0#4` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithSatImmZero
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithSatKit
open IsaWitness.Release.FormsStep.VectorArithSatKit2

private theorem eod_split {F : Type} {D : Bool → F → Prog} {see : Int} {occs : List Nat}
    {c : Case F} {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ Forms.Impl.EodCases.cases D see occs) (hctx : c.ctx.Holds r) :
    (c = Forms.Impl.EodCases.caseB D see occs false ∧ featureAt r .FEAT_BTI = false) ∨
    (c = Forms.Impl.EodCases.caseB D see occs true ∧ featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · right; exact ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem step_SqrshrnVector : Forms.VectorArithmetic.SqrshrnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  by_cases hz : x.immh = 0#4
  · rcases eod_split hc hctx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
      dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrnVector.body]
      simp only [hz, ↓reduceIte]
      exact VectorArithImmZero.step_sqrshrnVector_zero x.q x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrnVector.encode x) pc s ready
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq (himmh.trans hz) himmb hrn hrd)
  · have hg : (Forms.VectorArithmetic.SqrshrnVector.selected x.immh x.q).map toNarrowGeom =
        VectorArithSatNarrowShrnA.SqrshrnVector.selected x.immh x.q := by
      unfold Forms.VectorArithmetic.SqrshrnVector.selected
        VectorArithSatNarrowShrnA.SqrshrnVector.selected
      by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnA.hiSize x.immh == 3#2) = true
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) = true := hcond
        simp only [hcond, hcond', ↓reduceIte]; rfl
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) ≠ true := hcond
        simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
        have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
          VectorArithSatNarrowShrnA.hiSize x.immh := rfl
        rw [hhi, ← layout_eq (VectorArithSatNarrowShrnA.hiSize x.immh) false]
        cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
          (VectorArithSatNarrowShrnA.hiSize x.immh) false with
        | none => rfl
        | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
    have hp : Forms.VectorArithmetic.SqrshrnVector.exec.prog x =
        VectorArithSatNarrowShrnA.SqrshrnVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
      dsimp only [Forms.VectorArithmetic.SqrshrnVector.exec,
        Forms.VectorArithmetic.SaturatingResult.guardedExec,
          VectorArithSatNarrowShrnA.SqrshrnVector.prog]
      rw [← hg]
      cases h : Forms.VectorArithmetic.SqrshrnVector.selected x.immh x.q with
      | none => rfl
      | some g =>
        simp only [Option.map]
        exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
    rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrnVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnA.SqrshrnVector.step_sqrshrnVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrnVector.encode x) pc s false ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrnVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnA.SqrshrnVector.step_sqrshrnVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrnVector.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz

public theorem step_SqrshrunVector : Forms.VectorArithmetic.SqrshrunVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SqrshrunVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SqrshrunVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  by_cases hz : x.immh = 0#4
  · rcases eod_split hc hctx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
      dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrunVector.body]
      simp only [hz, ↓reduceIte]
      exact VectorArithImmZero.step_sqrshrunVector_zero x.q x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrunVector.encode x) pc s ready
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq (himmh.trans hz) himmb hrn hrd)
  · have hg : (Forms.VectorArithmetic.SqrshrunVector.selected x.immh x.q).map toNarrowGeom =
        VectorArithSatNarrowShrnB.SqrshrunVector.selected x.immh x.q := by
      unfold Forms.VectorArithmetic.SqrshrunVector.selected
        VectorArithSatNarrowShrnB.SqrshrunVector.selected
      by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) = true := hcond
        simp only [hcond, hcond', ↓reduceIte]; rfl
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) ≠ true := hcond
        simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
        have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
          VectorArithSatNarrowShrnB.hiSize x.immh := rfl
        rw [hhi, ← layout_eq (VectorArithSatNarrowShrnB.hiSize x.immh) false]
        cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
          (VectorArithSatNarrowShrnB.hiSize x.immh) false with
        | none => rfl
        | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
    have hp : Forms.VectorArithmetic.SqrshrunVector.exec.prog x =
        VectorArithSatNarrowShrnB.SqrshrunVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
      dsimp only [Forms.VectorArithmetic.SqrshrunVector.exec,
        Forms.VectorArithmetic.SaturatingResult.guardedExec,
          VectorArithSatNarrowShrnB.SqrshrunVector.prog]
      rw [← hg]
      cases h : Forms.VectorArithmetic.SqrshrunVector.selected x.immh x.q with
      | none => rfl
      | some g =>
        simp only [Option.map]
        exact satProg_eq _ _ (fun r => shiftUnsigned_value_eq g _ _ _ _ r)
    rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrunVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnB.SqrshrunVector.step_sqrshrunVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrunVector.encode x) pc s false ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.SqrshrunVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnB.SqrshrunVector.step_sqrshrunVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.SqrshrunVector.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz

public theorem step_UqrshrnVector : Forms.VectorArithmetic.UqrshrnVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.UqrshrnVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.UqrshrnVector.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  by_cases hz : x.immh = 0#4
  · rcases eod_split hc hctx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (
      dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.UqrshrnVector.body]
      simp only [hz, ↓reduceIte]
      exact VectorArithImmZero.step_uqrshrnVector_zero x.q x.immb x.rn x.rd
        (Forms.VectorArithmetic.UqrshrnVector.encode x) pc s ready
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq (himmh.trans hz) himmb hrn hrd)
  · have hg : (Forms.VectorArithmetic.UqrshrnVector.selected x.immh x.q).map toNarrowGeom =
        VectorArithSatNarrowShrnB.UqrshrnVector.selected x.immh x.q := by
      unfold Forms.VectorArithmetic.UqrshrnVector.selected
        VectorArithSatNarrowShrnB.UqrshrnVector.selected
      by_cases hcond : (x.immh == 0#4 || VectorArithSatNarrowShrnB.hiSize x.immh == 3#2) = true
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) = true := hcond
        simp only [hcond, hcond', ↓reduceIte]; rfl
      · have hcond' : (x.immh == 0#4 ||
          Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh == 3#2) ≠ true := hcond
        simp only [hcond, hcond', Bool.false_eq_true, ↓reduceIte]
        have hhi : Forms.VectorArithmetic.SaturatingNarrowForms.hiSize x.immh =
          VectorArithSatNarrowShrnB.hiSize x.immh := rfl
        rw [hhi, ← layout_eq (VectorArithSatNarrowShrnB.hiSize x.immh) false]
        cases IsaWitness.Forms.Impl.Forms.VectorPermute.Layout.fromEncoding
          (VectorArithSatNarrowShrnB.hiSize x.immh) false with
        | none => rfl
        | some l => simp only [Option.map, narrowGeom_vector_eq]; rfl
    have hp : Forms.VectorArithmetic.UqrshrnVector.exec.prog x =
        VectorArithSatNarrowShrnB.UqrshrnVector.prog ⟨x.q, x.immh, x.immb, x.rn, x.rd⟩ := by
      dsimp only [Forms.VectorArithmetic.UqrshrnVector.exec,
        Forms.VectorArithmetic.SaturatingResult.guardedExec,
          VectorArithSatNarrowShrnB.UqrshrnVector.prog]
      rw [← hg]
      cases h : Forms.VectorArithmetic.UqrshrnVector.selected x.immh x.q with
      | none => rfl
      | some g =>
        simp only [Option.map]
        exact satProg_eq _ _ (fun r => shift_value_eq g _ _ _ _ _ r)
    rcases eod_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.UqrshrnVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnB.UqrshrnVector.step_uqrshrnVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.UqrshrnVector.encode x) pc s false ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz
    · dsimp only [Forms.Impl.EodCases.caseB, Forms.VectorArithmetic.UqrshrnVector.body]
      simp only [hz, ↓reduceIte, hp]
      exact VectorArithSatNarrowShrnB.UqrshrnVector.step_uqrshrnVector x.q x.immh x.immb x.rn x.rd
        (Forms.VectorArithmetic.UqrshrnVector.encode x) pc s true ready hbti
        (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hz

end IsaWitness.Release.FormsStep.VectorArithSatImmZero
