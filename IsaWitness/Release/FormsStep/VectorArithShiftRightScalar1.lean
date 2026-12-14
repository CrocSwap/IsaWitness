/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithShiftRightScalar1:
    `FormData.Step` for 8 VectorArithmetic ShiftRight Scalar forms (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftRightScalar1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open Wave3Bridges

public theorem step_SshrScalar : Forms.VectorArithmetic.SshrScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SshrScalar.exec.prog x =
      VectorArithShiftRightScalar.scalarShiftProg false false false x.immh x.immb
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg : (Forms.VectorArithmetic.SshrScalar.selected x.immh).map toShape =
        VectorArithShiftRightKernel.scalarShape x.immh := sr_scalarShape_eq x.immh
    have ha := sr_amount_eq x.immh x.immb
    dsimp only [Forms.VectorArithmetic.SshrScalar.exec, Forms.VectorArithmetic.SshrScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SshrScalar.dst,
      Forms.VectorArithmetic.SshrScalar.src, VectorArithShiftRightScalar.scalarShiftProg]
    rw [← hg]
    cases hs : Forms.VectorArithmetic.SshrScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.map]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SshrScalar.result,
          Forms.VectorArithmetic.SshrScalar.dst, Forms.VectorArithmetic.SshrScalar.src,
          VectorArithShiftRightScalar.scalarShiftResult]
        rw [← hg, hs]
        simp only [Option.map]
        exact (shiftRight_value_eq g _ false false false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
          x.rn.isLt⟩ r).trans
          (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
            (toShape g) sh false false false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r) ha))
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftRightScalar.step_sshrScalar x.immh x.immb x.rn x.rd _ pc s false ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftRightScalar.step_sshrScalar x.immh x.immb x.rn x.rd _ pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

public theorem step_SrshrScalar : Forms.VectorArithmetic.SrshrScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrScalar.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrScalar.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrScalar.encode, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorArithmetic.SrshrScalar.exec.prog x =
      VectorArithShiftRightScalar.scalarShiftProg false true false x.immh x.immb
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    have hg : (Forms.VectorArithmetic.SrshrScalar.selected x.immh).map toShape =
        VectorArithShiftRightKernel.scalarShape x.immh := sr_scalarShape_eq x.immh
    have ha := sr_amount_eq x.immh x.immb
    dsimp only [Forms.VectorArithmetic.SrshrScalar.exec,
      Forms.VectorArithmetic.SrshrScalar.execution,
      Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SrshrScalar.dst,
      Forms.VectorArithmetic.SrshrScalar.src, VectorArithShiftRightScalar.scalarShiftProg]
    rw [← hg]
    cases hs : Forms.VectorArithmetic.SrshrScalar.selected x.immh with
    | none => rfl
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.map]
      exact vectorResult_prog_eq _ ⟨x.rd.toNat, x.rd.isLt⟩ (fun r => by
        dsimp only [Forms.VectorArithmetic.SrshrScalar.result,
          Forms.VectorArithmetic.SrshrScalar.dst, Forms.VectorArithmetic.SrshrScalar.src,
          VectorArithShiftRightScalar.scalarShiftResult]
        rw [← hg, hs]
        simp only [Option.map]
        exact (shiftRight_value_eq g _ false true false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
          x.rn.isLt⟩ r).trans
          (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
            (toShape g) sh false true false ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ r) ha))
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorArithShiftRightScalar.step_srshrScalar x.immh x.immb x.rn x.rd _ pc s false ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd
  · rw [caseOn_eq hp]
    exact VectorArithShiftRightScalar.step_srshrScalar x.immh x.immb x.rn x.rd _ pc s true ready
      hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himmh himmb hrn hrd

end IsaWitness.Release.FormsStep.VectorArithShiftRightScalar1
