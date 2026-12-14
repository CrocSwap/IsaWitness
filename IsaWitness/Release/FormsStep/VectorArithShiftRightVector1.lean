/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithShiftRightVector1:
    `FormData.Step` for `SshrVector` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftRightVector1
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open Wave3Bridges

public theorem step_SshrVector : Forms.VectorArithmetic.SshrVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.encode,
      Forms.VectorArithmetic.SshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.encode,
      Forms.VectorArithmetic.SshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.encode,
      Forms.VectorArithmetic.SshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.encode,
      Forms.VectorArithmetic.SshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SshrVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.encode,
      Forms.VectorArithmetic.SshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SshrVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.SshrVector.exec.prog x =
      VectorArithShiftRightVector.vectorShiftProg false false false x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
    rcases bit1_cases q with rfl | rfl
    · have hg : (Forms.VectorArithmetic.SshrVector.selected immh 0#1).map toShape =
          VectorArithShiftRightKernel.vectorShape immh 0#1 := sr_vectorShape_eq immh 0#1 hnz
      have ha := sr_amount_eq immh immb
      dsimp only [Forms.VectorArithmetic.SshrVector.exec,
        Forms.VectorArithmetic.SshrVector.execution,
        Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SshrVector.dst,
        Forms.VectorArithmetic.SshrVector.src, VectorArithShiftRightVector.vectorShiftProg,
        Forms.VectorArithmetic.SshrVector.Fields.q, Forms.VectorArithmetic.SshrVector.Fields.immh,
        Forms.VectorArithmetic.SshrVector.Fields.immb, Forms.VectorArithmetic.SshrVector.Fields.rn,
        Forms.VectorArithmetic.SshrVector.Fields.rd]
      rw [← hg]
      cases hs : Forms.VectorArithmetic.SshrVector.selected immh 0#1 with
      | none => rfl
      | some g =>
        simp only [Option.isSome_some, ↓reduceIte, Option.map]
        exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SshrVector.result,
            Forms.VectorArithmetic.SshrVector.dst, Forms.VectorArithmetic.SshrVector.src,
            VectorArithShiftRightVector.vectorShiftResult,
            Forms.VectorArithmetic.SshrVector.Fields.q,
              Forms.VectorArithmetic.SshrVector.Fields.immh,
            Forms.VectorArithmetic.SshrVector.Fields.immb,
              Forms.VectorArithmetic.SshrVector.Fields.rn,
            Forms.VectorArithmetic.SshrVector.Fields.rd]
          rw [← hg, hs]
          simp only [Option.map]
          exact (shiftRight_value_eq g _ false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩ r).trans
            (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
              (toShape g) sh false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r) ha))
    · have hg : (Forms.VectorArithmetic.SshrVector.selected immh 1#1).map toShape =
          VectorArithShiftRightKernel.vectorShape immh 1#1 := sr_vectorShape_eq immh 1#1 hnz
      have ha := sr_amount_eq immh immb
      dsimp only [Forms.VectorArithmetic.SshrVector.exec,
        Forms.VectorArithmetic.SshrVector.execution,
        Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SshrVector.dst,
        Forms.VectorArithmetic.SshrVector.src, VectorArithShiftRightVector.vectorShiftProg,
        Forms.VectorArithmetic.SshrVector.Fields.q, Forms.VectorArithmetic.SshrVector.Fields.immh,
        Forms.VectorArithmetic.SshrVector.Fields.immb, Forms.VectorArithmetic.SshrVector.Fields.rn,
        Forms.VectorArithmetic.SshrVector.Fields.rd]
      rw [← hg]
      cases hs : Forms.VectorArithmetic.SshrVector.selected immh 1#1 with
      | none => rfl
      | some g =>
        simp only [Option.isSome_some, ↓reduceIte, Option.map]
        exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SshrVector.result,
            Forms.VectorArithmetic.SshrVector.dst, Forms.VectorArithmetic.SshrVector.src,
            VectorArithShiftRightVector.vectorShiftResult,
            Forms.VectorArithmetic.SshrVector.Fields.q,
              Forms.VectorArithmetic.SshrVector.Fields.immh,
            Forms.VectorArithmetic.SshrVector.Fields.immb,
              Forms.VectorArithmetic.SshrVector.Fields.rn,
            Forms.VectorArithmetic.SshrVector.Fields.rd]
          rw [← hg, hs]
          simp only [Option.map]
          exact (shiftRight_value_eq g _ false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩ r).trans
            (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
              (toShape g) sh false false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r) ha))
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftRightVector.step_sshrVector x.q x.immh x.immb x.rn x.rd _ pc s false ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hnz hq himmh himmb hrn hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftRightVector.step_sshrVector x.q x.immh x.immb x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hnz hq himmh himmb hrn hrd

end IsaWitness.Release.FormsStep.VectorArithShiftRightVector1
