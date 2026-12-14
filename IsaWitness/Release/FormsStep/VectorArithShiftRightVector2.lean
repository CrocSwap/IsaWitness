/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorArithWave3Kit

/-! # Release.FormsStep.VectorArithShiftRightVector2:
    `FormData.Step` for `SrshrVector` (D1100) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorArithShiftRightVector2
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit
open IsaWitness.Release.FormsStep.VectorArithKit
open IsaWitness.Release.FormsStep.VectorArithBasicKit
open IsaWitness.Release.FormsStep.VectorArithWave3Kit
open Wave3Bridges

public theorem step_SrshrVector : Forms.VectorArithmetic.SrshrVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.encode,
      Forms.VectorArithmetic.SrshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmh : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrVector.encode x) 19 4 = x.immh := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.encode,
      Forms.VectorArithmetic.SrshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himmb : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrVector.encode x) 16 3 = x.immb := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.encode,
      Forms.VectorArithmetic.SrshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.encode,
      Forms.VectorArithmetic.SrshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorArithmetic.SrshrVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.encode,
      Forms.VectorArithmetic.SrshrVector.Raw.encode,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hnz : x.immh ≠ 0#4 := fun h0 => x.property (by
    have h0' : x.val.immh = 0#4 := h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorArithmetic.SrshrVector.Raw.encode, h0',
      BitVec.getLsbD_and, BitVec.getLsbD_append]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega)
  have hp : Forms.VectorArithmetic.SrshrVector.exec.prog x =
      VectorArithShiftRightVector.vectorShiftProg false true false x.immh x.immb x.q
        ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ := by
    rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
    rcases bit1_cases q with rfl | rfl
    · have hg : (Forms.VectorArithmetic.SrshrVector.selected immh 0#1).map toShape =
          VectorArithShiftRightKernel.vectorShape immh 0#1 := sr_vectorShape_eq immh 0#1 hnz
      have ha := sr_amount_eq immh immb
      dsimp only [Forms.VectorArithmetic.SrshrVector.exec,
        Forms.VectorArithmetic.SrshrVector.execution,
        Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SrshrVector.dst,
        Forms.VectorArithmetic.SrshrVector.src, VectorArithShiftRightVector.vectorShiftProg,
        Forms.VectorArithmetic.SrshrVector.Fields.q, Forms.VectorArithmetic.SrshrVector.Fields.immh,
        Forms.VectorArithmetic.SrshrVector.Fields.immb,
          Forms.VectorArithmetic.SrshrVector.Fields.rn,
        Forms.VectorArithmetic.SrshrVector.Fields.rd]
      rw [← hg]
      cases hs : Forms.VectorArithmetic.SrshrVector.selected immh 0#1 with
      | none => rfl
      | some g =>
        simp only [Option.isSome_some, ↓reduceIte, Option.map]
        exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SrshrVector.result,
            Forms.VectorArithmetic.SrshrVector.dst, Forms.VectorArithmetic.SrshrVector.src,
            VectorArithShiftRightVector.vectorShiftResult,
            Forms.VectorArithmetic.SrshrVector.Fields.q,
              Forms.VectorArithmetic.SrshrVector.Fields.immh,
            Forms.VectorArithmetic.SrshrVector.Fields.immb,
              Forms.VectorArithmetic.SrshrVector.Fields.rn,
            Forms.VectorArithmetic.SrshrVector.Fields.rd]
          rw [← hg, hs]
          simp only [Option.map]
          exact (shiftRight_value_eq g _ false true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩ r).trans
            (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
              (toShape g) sh false true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r) ha))
    · have hg : (Forms.VectorArithmetic.SrshrVector.selected immh 1#1).map toShape =
          VectorArithShiftRightKernel.vectorShape immh 1#1 := sr_vectorShape_eq immh 1#1 hnz
      have ha := sr_amount_eq immh immb
      dsimp only [Forms.VectorArithmetic.SrshrVector.exec,
        Forms.VectorArithmetic.SrshrVector.execution,
        Forms.Impl.VectorResult.sizedExecSpec, Forms.VectorArithmetic.SrshrVector.dst,
        Forms.VectorArithmetic.SrshrVector.src, VectorArithShiftRightVector.vectorShiftProg,
        Forms.VectorArithmetic.SrshrVector.Fields.q, Forms.VectorArithmetic.SrshrVector.Fields.immh,
        Forms.VectorArithmetic.SrshrVector.Fields.immb,
          Forms.VectorArithmetic.SrshrVector.Fields.rn,
        Forms.VectorArithmetic.SrshrVector.Fields.rd]
      rw [← hg]
      cases hs : Forms.VectorArithmetic.SrshrVector.selected immh 1#1 with
      | none => rfl
      | some g =>
        simp only [Option.isSome_some, ↓reduceIte, Option.map]
        exact vectorResult_prog_eq _ ⟨rd.toNat, rd.isLt⟩ (fun r => by
          dsimp only [Forms.VectorArithmetic.SrshrVector.result,
            Forms.VectorArithmetic.SrshrVector.dst, Forms.VectorArithmetic.SrshrVector.src,
            VectorArithShiftRightVector.vectorShiftResult,
            Forms.VectorArithmetic.SrshrVector.Fields.q,
              Forms.VectorArithmetic.SrshrVector.Fields.immh,
            Forms.VectorArithmetic.SrshrVector.Fields.immb,
              Forms.VectorArithmetic.SrshrVector.Fields.rn,
            Forms.VectorArithmetic.SrshrVector.Fields.rd]
          rw [← hg, hs]
          simp only [Option.map]
          exact (shiftRight_value_eq g _ false true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
            rn.isLt⟩ r).trans
            (congrArg (fun sh => VectorArithShiftRightKernel.shiftRightValue
              (toShape g) sh false true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ r) ha))
  rcases fieldReadyBti_split hc x hctx with ⟨hcprog, hbti⟩ | ⟨hcprog, hbti⟩
  · rw [hcprog, caseOff_eq hp]
    exact VectorArithShiftRightVector.step_srshrVector x.q x.immh x.immb x.rn x.rd _ pc s false
      ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hnz hq himmh himmb hrn hrd
  · rw [hcprog, caseOn_eq hp]
    exact VectorArithShiftRightVector.step_srshrVector x.q x.immh x.immb x.rn x.rd _ pc s true ready
      hbti (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hnz hq himmh himmb hrn hrd

end IsaWitness.Release.FormsStep.VectorArithShiftRightVector2
