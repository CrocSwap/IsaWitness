/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit

/-! # Release.FormsStep.VectorTransferMoveTbl: `FormData.Step` for 4 VectorTransfer forms
    (`Smov`, `Umov`, `Tbl`, `Tbx`, D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorTransferMoveTbl
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

private def toElemSize :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize → VectorTransferKernel.ElemSize
  | .byte => .byte
  | .half => .half
  | .word => .word
  | .double => .double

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

private theorem moveAllowed_eq (signed wide : Bool)
    (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.moveAllowed signed wide sz =
    VectorTransferKernel.moveAllowed signed wide (toElemSize sz) := by
  cases signed <;> cases wide <;> cases sz <;> rfl

private theorem moveValue_eq (signed wide : Bool)
    (sz : IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize)
    (iw lane : Nat) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.moveValue signed wide sz iw lane n r =
    VectorTransferKernel.moveValue signed wide (toElemSize sz) iw lane n r := by
  cases sz <;> (
    unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.moveValue VectorTransferKernel.moveValue
    rw [vectorLanes_element_eq]
    rfl)

private theorem collect_eq (regs : Nat) (n : Fin 32) (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.collect regs n r =
    VectorTransferKernel.collect regs n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.collect VectorTransferKernel.collect
  refine congrArg Prod.snd (list_foldl_congr (fun acc i => ?_) (n, 0) _)
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.collectStep VectorTransferKernel.collectStep
  rw [vectorLanes_insert_eq]
  rfl

private theorem lookupStep_eq {width regs : Nat} (table : BitVec (128 * regs))
    (indices : BitVec width) (acc : Int × BitVec width) (lane : Nat) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.lookupStep table indices acc lane =
    VectorTransferKernel.lookupStep table indices acc lane := by
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.lookupStep VectorTransferKernel.lookupStep
  rw [vectorLanes_element_eq indices lane 8]
  dsimp only; rw [vectorLanes_insert_eq, vectorLanes_element_eq]

private theorem tableValue_eq (isTbl wide : Bool) (regs : Nat) (d m n : Fin 32)
    (r : IsaWitness.ModelIface.Model.Regs) :
    IsaWitness.Forms.Impl.Forms.VectorTransfer.tableValue isTbl wide regs d m n r =
    VectorTransferKernel.tableValue isTbl wide regs d m n r := by
  unfold IsaWitness.Forms.Impl.Forms.VectorTransfer.tableValue VectorTransferKernel.tableValue
  rw [collect_eq regs n r]
  exact congrArg Prod.snd (list_foldl_congr (lookupStep_eq _ _) _ _)

public theorem step_Smov : Forms.VectorTransfer.Smov.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Smov.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Smov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Smov.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Smov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Smov.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Smov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Smov.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Smov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.Smov.exec.prog x =
      VectorTransferSmov.Smov.prog x.imm5 x.q x.rd ⟨x.rn.toNat, x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.Smov.exec, Forms.VectorTransfer.Smov.execution,
      VectorTransferSmov.Smov.prog]
    have hv : Forms.VectorTransfer.Smov.valid x.imm5 x.q =
        VectorTransferSmovQ0.Smov.valid x.imm5 x.q := by
      unfold Forms.VectorTransfer.Smov.valid VectorTransferSmovQ0.Smov.valid
        Forms.VectorTransfer.Smov.selectedSize VectorTransferSmovQ0.Smov.selectedSize
      rw [← decode_eq x.imm5, moveAllowed_eq]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 <;> rfl
    rw [hv]; split
    · dsimp only [Forms.VectorTransfer.Smov.result, Forms.VectorTransfer.Smov.src,
        Forms.VectorTransfer.Smov.selectedSize, VectorTransferSmovQ0.Smov.selectedSize]
      have hs := selected_eq x.imm5
      cases h : (IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5).getD .byte <;> (
        rw [h] at hs; rw [← hs]
        exact moveProg_eq _ _ (fun r => moveValue_eq true (x.q == 1#1) _ _ _ _ r))
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferSmov.Smov.step_smov x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.Smov.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferSmov.Smov.step_smov x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.Smov.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd

public theorem step_Umov : Forms.VectorTransfer.Umov.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Umov.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Umov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have himm5 : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Umov.encode x) 16 5 = x.imm5 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Umov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Umov.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Umov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Umov.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Umov.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.Umov.exec.prog x =
      VectorTransferUmovTbl.Umov.prog x.imm5 x.q x.rd ⟨x.rn.toNat, x.rn.isLt⟩ := by
    dsimp only [Forms.VectorTransfer.Umov.exec, Forms.VectorTransfer.Umov.execution,
      VectorTransferUmovTbl.Umov.prog]
    have hv : Forms.VectorTransfer.Umov.valid x.imm5 x.q =
        VectorTransferUmovQ0.Umov.valid x.imm5 x.q := by
      unfold Forms.VectorTransfer.Umov.valid VectorTransferUmovQ0.Umov.valid
        Forms.VectorTransfer.Umov.selectedSize VectorTransferUmovQ0.Umov.selectedSize
      rw [← decode_eq x.imm5, moveAllowed_eq]
      cases IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5 <;> rfl
    rw [hv]; split
    · dsimp only [Forms.VectorTransfer.Umov.result, Forms.VectorTransfer.Umov.src,
        Forms.VectorTransfer.Umov.selectedSize, VectorTransferUmovQ0.Umov.selectedSize]
      have hs := selected_eq x.imm5
      cases h : (IsaWitness.Forms.Impl.Forms.VectorTransfer.ElemSize.decode x.imm5).getD .byte <;> (
        rw [h] at hs; rw [← hs]
        exact moveProg_eq _ _ (fun r => moveValue_eq false (x.q == 1#1) _ _ _ _ r))
    · rfl
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferUmovTbl.Umov.step_umov x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.Umov.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferUmovTbl.Umov.step_umov x.q x.imm5 x.rn x.rd
      (Forms.VectorTransfer.Umov.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq himm5 hrn hrd

public theorem step_Tbl : Forms.VectorTransfer.Tbl.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbl.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbl.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hlen : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbl.encode x) 13 2 = x.len := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbl.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbl.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.Tbl.exec.prog x =
      VectorTransferUmovTbl.Tbl.prog x.q x.len ⟨x.rd.toNat, x.rd.isLt⟩
        ⟨x.rm.toNat, x.rm.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ :=
    vectorResult_prog_eq _ _ (fun r => tableValue_eq true _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferUmovTbl.Tbl.step_tbl x.q x.rm x.len x.rn x.rd
      (Forms.VectorTransfer.Tbl.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hlen hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferUmovTbl.Tbl.step_tbl x.q x.rm x.len x.rn x.rd
      (Forms.VectorTransfer.Tbl.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hlen hrn hrd

public theorem step_Tbx : Forms.VectorTransfer.Tbx.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbx.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbx.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbx.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbx.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hlen : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbx.encode x) 13 2 = x.len := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbx.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbx.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbx.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorTransfer.Tbx.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorTransfer.Tbx.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : Forms.VectorTransfer.Tbx.exec.prog x =
      VectorTransferUmovTbl.Tbx.prog x.q x.len ⟨x.rd.toNat, x.rd.isLt⟩
        ⟨x.rm.toNat, x.rm.isLt⟩ ⟨x.rn.toNat, x.rn.isLt⟩ :=
    vectorResult_prog_eq _ _ (fun r => tableValue_eq false _ _ _ _ _ r)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorTransferUmovTbl.Tbx.step_tbx x.q x.rm x.len x.rn x.rd
      (Forms.VectorTransfer.Tbx.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hlen hrn hrd
  · rw [caseOn_eq hp]
    exact VectorTransferUmovTbl.Tbx.step_tbx x.q x.rm x.len x.rn x.rd
      (Forms.VectorTransfer.Tbx.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hlen hrn hrd

end IsaWitness.Release.FormsStep.VectorTransferMoveTbl
