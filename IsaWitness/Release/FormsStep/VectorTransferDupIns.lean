/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit

/-! # Release.FormsStep.VectorTransferDupIns: `FormData.Step` for 5 VectorTransfer forms
    (`DupScalar`, `DupVector`, `DupGeneral`, `InsVector`, `InsGeneral`, D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorTransferDupIns
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

private def toElemSize :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize → VectorTransferKernel.ElemSize
  | .byte => .byte
  | .half => .half
  | .word => .word
  | .double => .double

private def toSource :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.Source → VectorTransferKernel.Source
  | .vector => .vector
  | .general => .general

private theorem decode_eq (imm5 : BitVec 5) :
    (IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode imm5).map toElemSize =
    VectorTransferKernel.ElemSize.decode imm5 := by
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode
    VectorTransferKernel.ElemSize.decode
  by_cases h0 : imm5[0] = true <;> by_cases h1 : imm5[1] = true <;>
    by_cases h2 : imm5[2] = true <;> by_cases h3 : imm5[3] = true <;>
    simp [BitVec.getLsbD_eq_getElem, h0, h1, h2, h3, toElemSize]

private theorem selected_eq (imm5 : BitVec 5) :
    toElemSize ((IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode imm5).getD .byte) =
    (VectorTransferKernel.ElemSize.decode imm5).getD .byte := by
  rw [← decode_eq imm5]
  cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode imm5 <;> rfl


private theorem elemSize_lane_eq (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize)
    (imm5 : BitVec 5) :
    sz.lane imm5 = (toElemSize sz).lane imm5 := by
  cases sz <;> rfl

private theorem elemSize_insSrc_eq (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize)
    (imm4 : BitVec 4) :
    sz.otherLane imm4 = (toElemSize sz).otherLane imm4 := by
  cases sz <;> rfl

private theorem repeatElement_eq {width size : Nat} (count : Nat) (elt : BitVec size) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.repeatElement (width := width) count elt =
    VectorTransferKernel.repeatElement (width := width) count elt := by
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.repeatElement
    VectorTransferKernel.repeatElement
  exact list_foldl_congr (fun acc j => vectorLanes_insert_eq acc j size elt) 0 _

private theorem dupProg_eq (sites : List Nat) (d : Fin 32)
    (src : IsaWitness.Forms.Impl.Forms.VectorTransfer.Source)
    (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize)
    (scalar wide : Bool) (iw lane : Nat) (n : Fin 32) :
    IsaWitness.Forms.Impl.VectorResult.prog sites d
      (IsaWitness.Forms.Impl.Forms.VectorTransfer.dupValue src sz scalar wide iw lane n) =
    IsaWitness.Std.VectorResult.prog sites d
      (VectorTransferKernel.dupValue (toSource src) (toElemSize sz) scalar wide iw lane n) := by
  cases sz <;>
    exact vectorResult_prog_eq sites d (fun r => by
      unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.dupValue VectorTransferKernel.dupValue
      rw [repeatElement_eq]
      cases src with
      | vector =>
        unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.Source.value
          VectorTransferKernel.Source.value
        rw [vectorLanes_element_eq]; rfl
      | general => rfl)

private theorem insProg_eq (sites : List Nat) (d : Fin 32)
    (src : IsaWitness.Forms.Impl.Forms.VectorTransfer.Source)
    (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize)
    (iw sl dl : Nat) (n : Fin 32) :
    IsaWitness.Forms.Impl.VectorResult.prog sites d
      (IsaWitness.Forms.Impl.Forms.VectorTransfer.insValue src sz iw sl dl d n) =
    IsaWitness.Std.VectorResult.prog sites d
      (VectorTransferKernel.insValue (toSource src) (toElemSize sz) iw sl dl d n) := by
  cases sz <;>
    exact vectorResult_prog_eq sites d (fun r => by
      unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.insValue VectorTransferKernel.insValue
      rw [vectorLanes_insert_eq]
      cases src with
      | vector =>
        unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.Source.value
          VectorTransferKernel.Source.value
        rw [vectorLanes_element_eq]; rfl
      | general => rfl)

public theorem step_DupScalar : Forms.VectorTransfer.DupScalar.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupScalar.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupScalar.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupScalar.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupScalar.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.DupScalar.exec.prog x =
      VectorTransferDupIns.DupScalar.prog x.imm5 ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.DupScalar.exec, Forms.VectorTransfer.DupScalar.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpecWith, VectorTransferDupIns.DupScalar.prog]
    have hv : Forms.VectorTransfer.DupScalar.valid x.imm5 =
        VectorTransferDupIns.DupScalar.valid x.imm5 := by
      unfold Forms.VectorTransfer.DupScalar.valid VectorTransferDupIns.DupScalar.valid
      rw [← decode_eq x.imm5]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 with
      | none => rfl
      | some sz => cases sz <;> rfl
    rw [hv]; split
    · unfold Forms.VectorTransfer.DupScalar.result
      dsimp only [Forms.VectorTransfer.DupScalar.dst, Forms.VectorTransfer.DupScalar.src,
        Forms.VectorTransfer.DupScalar.selectedSize, VectorTransferDupIns.DupScalar.selectedSize]
      rw [← selected_eq x.imm5, ← elemSize_lane_eq]
      exact dupProg_eq _ _ _ _ _ _ _ _ _
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferDupIns.DupScalar.step_dup_scalar x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupScalar.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferDupIns.DupScalar.step_dup_scalar x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupScalar.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 hrn hrd

public theorem step_DupVector : Forms.VectorTransfer.DupVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupVector.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupVector.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.DupVector.exec.prog x =
      VectorTransferDupIns.DupVector.prog x.imm5 x.q ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.DupVector.exec, Forms.VectorTransfer.DupVector.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpecWith, VectorTransferDupIns.DupVector.prog]
    have hv : Forms.VectorTransfer.DupVector.valid x.imm5 x.q =
        VectorTransferDupIns.DupVector.valid x.imm5 x.q := by
      unfold Forms.VectorTransfer.DupVector.valid VectorTransferDupIns.DupVector.valid
        Forms.VectorTransfer.DupVector.selectedSize VectorTransferDupIns.DupVector.selectedSize
      rw [← decode_eq x.imm5]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 with
      | none => rfl
      | some sz => cases sz <;> rfl
    rw [hv]; split
    · unfold Forms.VectorTransfer.DupVector.result
      dsimp only [Forms.VectorTransfer.DupVector.dst, Forms.VectorTransfer.DupVector.src,
        Forms.VectorTransfer.DupVector.selectedSize, VectorTransferDupIns.DupVector.selectedSize]
      rw [← selected_eq x.imm5, ← elemSize_lane_eq]
      exact dupProg_eq _ _ _ _ _ _ _ _ _
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferDupIns.DupVector.step_dup_vector x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferDupIns.DupVector.step_dup_vector x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd

public theorem step_DupGeneral : Forms.VectorTransfer.DupGeneral.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupGeneral.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupGeneral.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupGeneral.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.DupGeneral.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.DupGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.DupGeneral.exec.prog x =
      VectorTransferDupIns.DupGeneral.prog x.imm5 x.q ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.DupGeneral.exec, Forms.VectorTransfer.DupGeneral.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpecWith, VectorTransferDupIns.DupGeneral.prog]
    have hv : Forms.VectorTransfer.DupGeneral.valid x.imm5 x.q =
        VectorTransferDupIns.DupGeneral.valid x.imm5 x.q := by
      unfold Forms.VectorTransfer.DupGeneral.valid VectorTransferDupIns.DupGeneral.valid
        Forms.VectorTransfer.DupGeneral.selectedSize VectorTransferDupIns.DupGeneral.selectedSize
      rw [← decode_eq x.imm5]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 with
      | none => rfl
      | some sz => cases sz <;> rfl
    rw [hv]; split
    · unfold Forms.VectorTransfer.DupGeneral.result
      dsimp only [Forms.VectorTransfer.DupGeneral.dst, Forms.VectorTransfer.DupGeneral.src,
        Forms.VectorTransfer.DupGeneral.selectedSize, VectorTransferDupIns.DupGeneral.selectedSize]
      rw [← selected_eq x.imm5]
      exact dupProg_eq _ _ _ _ _ _ _ _ _
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferDupIns.DupGeneral.step_dup_general x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupGeneral.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferDupIns.DupGeneral.step_dup_general x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.DupGeneral.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd

public theorem step_InsVector : Forms.VectorTransfer.InsVector.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsVector.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm4 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsVector.encode x) 11 4 = x.imm4 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsVector.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsVector.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsVector.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.InsVector.exec.prog x =
      VectorTransferDupIns.InsVector.prog x.imm5 x.imm4 ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.InsVector.exec, Forms.VectorTransfer.InsVector.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpecWith, VectorTransferDupIns.InsVector.prog]
    have hv : Forms.VectorTransfer.InsVector.valid x.imm5 =
        VectorTransferDupIns.InsVector.valid x.imm5 := by
      unfold Forms.VectorTransfer.InsVector.valid VectorTransferDupIns.InsVector.valid
      rw [← decode_eq x.imm5]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 with
      | none => rfl
      | some sz => cases sz <;> rfl
    rw [hv]; split
    · unfold Forms.VectorTransfer.InsVector.result
      dsimp only [Forms.VectorTransfer.InsVector.dst, Forms.VectorTransfer.InsVector.src,
        Forms.VectorTransfer.InsVector.selectedSize, VectorTransferDupIns.InsVector.selectedSize]
      rw [← selected_eq x.imm5, ← elemSize_lane_eq, ← elemSize_insSrc_eq]
      exact insProg_eq _ _ _ _ _ _ _ _
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferDupIns.InsVector.step_ins_vector x.imm5 x.imm4 x.rn x.rd
      (Forms.VectorTransfer.InsVector.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 himm4 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferDupIns.InsVector.step_ins_vector x.imm5 x.imm4 x.rn x.rd
      (Forms.VectorTransfer.InsVector.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 himm4 hrn hrd

public theorem step_InsGeneral : Forms.VectorTransfer.InsGeneral.data.Step := by
  intro c hc real _ x pc s ready hctx
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsGeneral.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsGeneral.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.InsGeneral.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.InsGeneral.encode, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.InsGeneral.exec.prog x =
      VectorTransferDupIns.InsGeneral.prog x.imm5 ⟨x.rd.toNat, x.rd.isLt⟩ ⟨x.rn.toNat,
        x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.InsGeneral.exec, Forms.VectorTransfer.InsGeneral.execution,
      IsaWitness.Forms.Impl.VectorResult.sizedExecSpecWith, VectorTransferDupIns.InsGeneral.prog]
    have hv : Forms.VectorTransfer.InsGeneral.valid x.imm5 =
        VectorTransferDupIns.InsGeneral.valid x.imm5 := by
      unfold Forms.VectorTransfer.InsGeneral.valid VectorTransferDupIns.InsGeneral.valid
      rw [← decode_eq x.imm5]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 with
      | none => rfl
      | some sz => cases sz <;> rfl
    rw [hv]; split
    · unfold Forms.VectorTransfer.InsGeneral.result
      dsimp only [Forms.VectorTransfer.InsGeneral.dst, Forms.VectorTransfer.InsGeneral.src,
        Forms.VectorTransfer.InsGeneral.selectedSize, VectorTransferDupIns.InsGeneral.selectedSize]
      rw [← selected_eq x.imm5, ← elemSize_lane_eq]
      exact insProg_eq _ _ _ _ _ _ _ _
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferDupIns.InsGeneral.step_ins_general x.imm5 x.rn x.rd
      (Forms.VectorTransfer.InsGeneral.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferDupIns.InsGeneral.step_ins_general x.imm5 x.rn x.rd
      (Forms.VectorTransfer.InsGeneral.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) himm5 hrn hrd

end IsaWitness.Release.FormsStep.VectorTransferDupIns
