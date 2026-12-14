/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.VectorKit

/-! # Release.FormsStep.VectorLogicalReg: `FormData.Step` for 8 VectorLogical reg forms (D1080) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.VectorLogicalReg
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.VectorKit

public theorem step_And : Forms.VectorLogical.And.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.And.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.And.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.And.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.And.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.And.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.And.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.And.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.And.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.And.sites Forms.VectorLogical.And.dst
      Forms.VectorLogical.And.value Forms.VectorLogical.And.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.maskSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.maskValue .and false (x.q == 1#1)
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_and x.q x.rm x.rn x.rd
      (Forms.VectorLogical.And.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_and x.q x.rm x.rn x.rd
      (Forms.VectorLogical.And.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_BicReg : Forms.VectorLogical.BicReg.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicReg.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicReg.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicReg.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.BicReg.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.BicReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.BicReg.sites Forms.VectorLogical.BicReg.dst
      Forms.VectorLogical.BicReg.value Forms.VectorLogical.BicReg.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.maskSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.maskValue .and true (x.q == 1#1)
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_bicReg x.q x.rm x.rn x.rd
      (Forms.VectorLogical.BicReg.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_bicReg x.q x.rm x.rn x.rd
      (Forms.VectorLogical.BicReg.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_Orn : Forms.VectorLogical.Orn.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Orn.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Orn.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Orn.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Orn.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Orn.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Orn.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Orn.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Orn.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Orn.sites Forms.VectorLogical.Orn.dst
      Forms.VectorLogical.Orn.value Forms.VectorLogical.Orn.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.maskSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.maskValue .or true (x.q == 1#1)
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_orn x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Orn.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_orn x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Orn.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_OrrReg : Forms.VectorLogical.OrrReg.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrReg.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrReg.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrReg.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.OrrReg.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.OrrReg.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.OrrReg.sites Forms.VectorLogical.OrrReg.dst
      Forms.VectorLogical.OrrReg.value Forms.VectorLogical.OrrReg.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.maskSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.maskValue .or false (x.q == 1#1)
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_orrReg x.q x.rm x.rn x.rd
      (Forms.VectorLogical.OrrReg.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_orrReg x.q x.rm x.rn x.rd
      (Forms.VectorLogical.OrrReg.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_Bif : Forms.VectorLogical.Bif.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bif.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bif.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bif.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bif.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bif.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bif.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bif.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bif.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Bif.sites Forms.VectorLogical.Bif.dst
      Forms.VectorLogical.Bif.value Forms.VectorLogical.Bif.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.bitSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.bitValue .VBitOp_VBIF (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_bif x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bif.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_bif x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bif.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_Bit : Forms.VectorLogical.Bit.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bit.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bit.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bit.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bit.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bit.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bit.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bit.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bit.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Bit.sites Forms.VectorLogical.Bit.dst
      Forms.VectorLogical.Bit.value Forms.VectorLogical.Bit.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.bitSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.bitValue .VBitOp_VBIT (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_bit x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bit.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_bit x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bit.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_Bsl : Forms.VectorLogical.Bsl.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bsl.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bsl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bsl.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bsl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bsl.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bsl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Bsl.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Bsl.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Bsl.sites Forms.VectorLogical.Bsl.dst
      Forms.VectorLogical.Bsl.value Forms.VectorLogical.Bsl.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.bitSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.bitValue .VBitOp_VBSL (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_bsl x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bsl.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_bsl x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Bsl.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

public theorem step_Eor : Forms.VectorLogical.Eor.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Eor.encode x) 30 1 = x.q := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Eor.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases i with _ | i; · simp (config := {decide := true})
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Eor.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Eor.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Eor.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Eor.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.VectorLogical.Eor.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.VectorLogical.Eor.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hp : (IsaWitness.Forms.Impl.VectorResult.sizedExecSpec
      Forms.VectorLogical.Eor.sites Forms.VectorLogical.Eor.dst
      Forms.VectorLogical.Eor.value Forms.VectorLogical.Eor.value_reads).prog x =
      IsaWitness.Std.VectorResult.prog VectorLogical.bitSites ⟨x.rd.toNat, x.rd.isLt⟩
        (VectorLogical.bitValue .VBitOp_VEOR (x.q == 1#1) ⟨x.rd.toNat, x.rd.isLt⟩
          ⟨x.rn.toNat, x.rn.isLt⟩ ⟨x.rm.toNat, x.rm.isLt⟩) :=
    vectorResult_prog_eq _ _ (fun _ => rfl)
  rcases bti_split hc hctx with ⟨rfl, hbti⟩ | ⟨rfl, hbti⟩
  · rw [caseOff_eq hp]
    exact VectorLogical.step_eor x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Eor.encode x) pc s false ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd
  · rw [caseOn_eq hp]
    exact VectorLogical.step_eor x.q x.rm x.rn x.rd
      (Forms.VectorLogical.Eor.encode x) pc s true ready hbti
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hq hrm hrn hrd

end IsaWitness.Release.FormsStep.VectorLogicalReg
