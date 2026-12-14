/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithShiftRightScalar2:
    `FormData.Step` for 8 VectorArithmetic ShiftRight Scalar forms (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftRightScalar2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open Wave3Bridges

public theorem step_SsraScalar : Forms.VectorArithmetic.SsraScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SsraScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SsraScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SsraScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SsraScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SsraScalar.exec.prog x =
      VectorArithShiftRightScalar.scalarShiftProg true false false x.immh x.immb
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg : (Forms.VectorArithmetic.SsraScalar.selected x.immh).map toShape =
        VectorArithShiftRightKernel.scalarShape x.immh := sr_scalarShape_eq x.immh
    have ha := sr_amount_eq x.immh x.immb
    dsimp only [Forms.VectorArithmetic.SsraScalar.exec, Forms.VectorArithmetic.SsraScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SsraScalar.dst,
      Forms.VectorArithmetic.SsraScalar.src, VectorArithShiftRightScalar.scalarShiftProg]
    rw [← hg]
    cases hs : Forms.VectorArithmetic.SsraScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.map]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SsraScalar.result,
          Forms.VectorArithmetic.SsraScalar.dst, Forms.VectorArithmetic.SsraScalar.src,
          VectorArithShiftRightScalar.scalarShiftResult]
        rw [← hg, hs]
        simp only [Option.map]
        exact (shiftRight_value_eq g _ true false false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
          x.rn.isLt⟩ r).trans
          (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
            (toShape g) sh true false false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r) ha))
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftRightScalar.step_ssraScalar x.immh x.immb x.rn x.rd _ pc s false ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftRightScalar.step_ssraScalar x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SrsraScalar : Forms.VectorArithmetic.SrsraScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrsraScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrsraScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrsraScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrsraScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrsraScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SrsraScalar.exec.prog x =
      VectorArithShiftRightScalar.scalarShiftProg true true false x.immh x.immb
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg : (Forms.VectorArithmetic.SrsraScalar.selected x.immh).map toShape =
        VectorArithShiftRightKernel.scalarShape x.immh := sr_scalarShape_eq x.immh
    have ha := sr_amount_eq x.immh x.immb
    dsimp only [Forms.VectorArithmetic.SrsraScalar.exec,
      Forms.VectorArithmetic.SrsraScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SrsraScalar.dst,
      Forms.VectorArithmetic.SrsraScalar.src, VectorArithShiftRightScalar.scalarShiftProg]
    rw [← hg]
    cases hs : Forms.VectorArithmetic.SrsraScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.map]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SrsraScalar.result,
          Forms.VectorArithmetic.SrsraScalar.dst, Forms.VectorArithmetic.SrsraScalar.src,
          VectorArithShiftRightScalar.scalarShiftResult]
        rw [← hg, hs]
        simp only [Option.map]
        exact (shiftRight_value_eq g _ true true false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
          x.rn.isLt⟩ r).trans
          (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
            (toShape g) sh true true false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r) ha))
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftRightScalar.step_srsraScalar x.immh x.immb x.rn x.rd _ pc s false ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftRightScalar.step_srsraScalar x.immh x.immb x.rn x.rd _ pc s true ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

end IsaWitness.Release.FormsStep.VectorArithShiftRightScalar2
