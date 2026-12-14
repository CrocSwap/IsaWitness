/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithShiftLeft:
    `FormData.Step` for 6 VectorArithmetic ShiftLeft/Insert forms (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftLeft
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open Wave3Bridges

public theorem step_ShlScalar : Forms.VectorArithmetic.ShlScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.ShlScalar.exec.prog x =
      VectorArithShiftLeft.shlScalarProg x.immh x.immb ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorArithmetic.ShlScalar.exec, Forms.VectorArithmetic.ShlScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.ShlScalar.selected,
      Forms.VectorArithmetic.ShlScalar.dst, Forms.VectorArithmetic.ShlScalar.src,
      VectorArithShiftLeft.shlScalarProg, VectorArithShiftLeft.siScalarProg]
    rw [immh_getLsbD3_eq_not_lt]
    by_cases hlt : x.immh.toNat < 8
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none]
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Option.isSome_some]
      have ha := leftAmount_eq x.immh x.immb (fun h0 => hlt (by rw [h0]; decide))
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.ShlScalar.result,
          Forms.VectorArithmetic.ShlScalar.selected,
          Forms.VectorArithmetic.ShlScalar.dst, Forms.VectorArithmetic.ShlScalar.src]
        simp only [hlt, ↓reduceIte]
        rw [ha]
        exact shiftLeftScalar_value_eq .scalar _ ⟨x.rn.toNat, x.rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftLeft.step_shl_scalar x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftLeft.step_shl_scalar x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SliScalar : Forms.VectorArithmetic.SliScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SliScalar.exec.prog x =
      VectorArithShiftLeft.siScalarProg false x.immh x.immb ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorArithmetic.SliScalar.exec, Forms.VectorArithmetic.SliScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SliScalar.selected,
      Forms.VectorArithmetic.SliScalar.dst, Forms.VectorArithmetic.SliScalar.src,
      VectorArithShiftLeft.shlScalarProg, VectorArithShiftLeft.siScalarProg]
    rw [immh_getLsbD3_eq_not_lt]
    by_cases hlt : x.immh.toNat < 8
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none]
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Option.isSome_some]
      have ha := leftAmount_eq x.immh x.immb (fun h0 => hlt (by rw [h0]; decide))
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SliScalar.result,
          Forms.VectorArithmetic.SliScalar.selected,
          Forms.VectorArithmetic.SliScalar.dst, Forms.VectorArithmetic.SliScalar.src]
        simp only [hlt, ↓reduceIte, Bool.false_eq_true]
        rw [ha]
        exact shiftInsert_value_eq .scalar false _ ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
          x.rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftLeft.step_sli_scalar x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftLeft.step_sli_scalar x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SriScalar : Forms.VectorArithmetic.SriScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SriScalar.exec.prog x =
      VectorArithShiftLeft.siScalarProg true x.immh x.immb ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorArithmetic.SriScalar.exec, Forms.VectorArithmetic.SriScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SriScalar.selected,
      Forms.VectorArithmetic.SriScalar.dst, Forms.VectorArithmetic.SriScalar.src,
      VectorArithShiftLeft.shlScalarProg, VectorArithShiftLeft.siScalarProg]
    rw [immh_getLsbD3_eq_not_lt]
    by_cases hlt : x.immh.toNat < 8
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none]
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, Option.isSome_some]
      have ha := shiftInsert_amount_eq x.immh x.immb (fun h0 => hlt (by rw [h0]; decide))
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SriScalar.result,
          Forms.VectorArithmetic.SriScalar.selected,
          Forms.VectorArithmetic.SriScalar.dst, Forms.VectorArithmetic.SriScalar.src]
        simp only [hlt, ↓reduceIte]
        rw [ha]
        exact shiftInsert_value_eq .scalar true _ ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftLeft.step_sri_scalar x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftLeft.step_sri_scalar x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_ShlVector : Forms.VectorArithmetic.ShlVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.encode,
      Forms.VectorArithmetic.ShlVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.encode,
      Forms.VectorArithmetic.ShlVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.encode,
      Forms.VectorArithmetic.ShlVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.encode,
      Forms.VectorArithmetic.ShlVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.ShlVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.encode,
      Forms.VectorArithmetic.ShlVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.ShlVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.ShlVector.exec.prog x =
      VectorArithShiftLeft.shlVecProg x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg := immhLayout_eq x.immh (x.q == 1#1) hnz
    dsimp only [Forms.VectorArithmetic.ShlVector.exec, Forms.VectorArithmetic.PairSpec.exec,
      Forms.VectorArithmetic.ShlVector.wide, Forms.VectorArithmetic.ShlVector.dst,
      Forms.VectorArithmetic.ShlVector.src, VectorArithShiftLeft.shlVecProg]
    rw [← hg]
    cases h : Forms.VectorArithmetic.ShlVector.selected x.immh (x.q == 1#1) with
    | none => rfl
    | some l =>
      have ha := shlVec_amount_eq l x.immh x.immb hnz h
      simp only [Option.map, ha]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩
        (fun r => shiftLeft_value_eq l _ ⟨x.rn.toNat, x.rn.isLt⟩ r)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftLeft.step_shl_vec x.q x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftLeft.step_shl_vec x.q x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_SliVector : Forms.VectorArithmetic.SliVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.encode,
      Forms.VectorArithmetic.SliVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.encode,
      Forms.VectorArithmetic.SliVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.encode,
      Forms.VectorArithmetic.SliVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.encode,
      Forms.VectorArithmetic.SliVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SliVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.encode,
      Forms.VectorArithmetic.SliVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SliVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.SliVector.exec.prog x =
      VectorArithShiftLeft.siVecProg false x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg := slVec_selected_eq x.immh x.q hnz
    have ha := leftAmount_eq x.immh x.immb hnz
    dsimp only [Forms.VectorArithmetic.SliVector.exec, Forms.VectorArithmetic.SliVector.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SliVector.dst,
      Forms.VectorArithmetic.SliVector.src, VectorArithShiftLeft.siVecProg]
    cases hl : VectorArithShiftLeftKernel.immhLayout x.immh (x.q == 1#1) with
    | none =>
      rw [hl] at hg
      cases hs : Forms.VectorArithmetic.SliVector.selected x.immh x.q with
      | none => rfl
      | some g => rw [hs] at hg; cases hg
    | some l =>
      rw [hl] at hg
      cases hs : Forms.VectorArithmetic.SliVector.selected x.immh x.q with
      | none => rw [hs] at hg; cases hg
      | some g =>
        rw [hs] at hg
        have hgs : toShape g = .vector l := Option.some.inj hg
        simp only [Option.isSome_some, ↓reduceIte]
        exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SliVector.result,
            Forms.VectorArithmetic.SliVector.dst, Forms.VectorArithmetic.SliVector.src]
          rw [hs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ha, shiftInsert_value_eq g false _ ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r,
            hgs]; rfl)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftLeft.step_sli_vec x.q x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftLeft.step_sli_vec x.q x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

public theorem step_SriVector : Forms.VectorArithmetic.SriVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.encode,
      Forms.VectorArithmetic.SriVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.encode,
      Forms.VectorArithmetic.SriVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.encode,
      Forms.VectorArithmetic.SriVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.encode,
      Forms.VectorArithmetic.SriVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SriVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.encode,
      Forms.VectorArithmetic.SriVector.Raw.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SriVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.SriVector.exec.prog x =
      VectorArithShiftLeft.siVecProg true x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg := sriVec_selected_eq x.immh x.q hnz
    have ha := shiftInsert_amount_eq x.immh x.immb hnz
    dsimp only [Forms.VectorArithmetic.SriVector.exec, Forms.VectorArithmetic.SriVector.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SriVector.dst,
      Forms.VectorArithmetic.SriVector.src, VectorArithShiftLeft.siVecProg]
    cases hl : VectorArithShiftLeftKernel.immhLayout x.immh (x.q == 1#1) with
    | none =>
      rw [hl] at hg
      cases hs : Forms.VectorArithmetic.SriVector.selected x.immh x.q with
      | none => rfl
      | some g => rw [hs] at hg; cases hg
    | some l =>
      rw [hl] at hg
      cases hs : Forms.VectorArithmetic.SriVector.selected x.immh x.q with
      | none => rw [hs] at hg; cases hg
      | some g =>
        rw [hs] at hg
        have hgs : toShape g = .vector l := Option.some.inj hg
        simp only [Option.isSome_some, ↓reduceIte]
        exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SriVector.result,
            Forms.VectorArithmetic.SriVector.dst, Forms.VectorArithmetic.SriVector.src]
          rw [hs]
          dsimp only
          rw [ha, shiftInsert_value_eq g true _ ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r,
            hgs]; rfl)
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftLeft.step_sri_vec x.q x.immh x.immb x.rn x.rd _ pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftLeft.step_sri_vec x.q x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himmh himmb hrn hrd hnz

end IsaWitness.Release.FormsStep.VectorArithShiftLeft
