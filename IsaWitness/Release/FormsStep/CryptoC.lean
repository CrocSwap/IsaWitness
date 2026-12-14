/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepCrypto
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.Crypto: `FormData.Step` for all 32 Crypto forms (D1073) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.CryptoC
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

private theorem fld_eq_extract (w : BitVec 32) (lo len : Nat) :
    IsaWitness.ModelIface.Decode.SimdRouting.fld w lo len = w.extractLsb' lo len := rfl

private theorem bti_split {F : Type} {exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F}
    {see : Int} {c : Case F} (hc : c ∈ IsaWitness.Forms.Impl.BtiStep.cases exec see [])
    {s : State} (hctx : c.ctx.Holds s.regs) :
    (c = IsaWitness.Forms.Impl.BtiStep.caseOff exec see [] ∧
      featureAt s.regs .FEAT_BTI = false) ∨
    (c = IsaWitness.Forms.Impl.BtiStep.caseOn exec see [] ∧
      featureAt s.regs .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact Or.inl ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Or.inr ⟨rfl, by simpa [Atom.holds] using hctx _ (List.Mem.head _)⟩
    · cases hc

public theorem step_sm3partw1_form : Forms.Crypto.SM3PARTW1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Part.step_sm3partw1 x.rm x.rn x.rd
      (Forms.Crypto.SM3PARTW1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSm3Part.step_sm3partw1 x.rm x.rn x.rd
      (Forms.Crypto.SM3PARTW1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sm3partw2_form : Forms.Crypto.SM3PARTW2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3PARTW2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3PARTW2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Part.step_sm3partw2 x.rm x.rn x.rd
      (Forms.Crypto.SM3PARTW2.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSm3Part.step_sm3partw2 x.rm x.rn x.rd
      (Forms.Crypto.SM3PARTW2.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sm3ss1_form : Forms.Crypto.SM3SS1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3SS1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3SS1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hra : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3SS1.encode x) 10 5 = x.ra := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3SS1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3SS1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3SS1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3SS1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3SS1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Part.step_sm3ss1 x.rm x.ra x.rn x.rd
      (Forms.Crypto.SM3SS1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd
  · exact CryptoSm3Part.step_sm3ss1 x.rm x.ra x.rn x.rd
      (Forms.Crypto.SM3SS1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd

public theorem step_sm3tt1a_form : Forms.Crypto.SM3TT1A.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1A.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1A.encode x) 12 2 = x.imm2 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1A.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1A.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Rounds.step_sm3tt1a x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT1A.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd
  · exact CryptoSm3Rounds.step_sm3tt1a x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT1A.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd

public theorem step_sm3tt1b_form : Forms.Crypto.SM3TT1B.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1B.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1B.encode x) 12 2 = x.imm2 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1B.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT1B.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT1B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Rounds.step_sm3tt1b x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT1B.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd
  · exact CryptoSm3Rounds.step_sm3tt1b x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT1B.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd

public theorem step_sm3tt2a_form : Forms.Crypto.SM3TT2A.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2A.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2A.encode x) 12 2 = x.imm2 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2A.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2A.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2A.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Rounds.step_sm3tt2a x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT2A.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd
  · exact CryptoSm3Rounds.step_sm3tt2a x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT2A.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd

public theorem step_sm3tt2b_form : Forms.Crypto.SM3TT2B.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2B.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2B.encode x) 12 2 = x.imm2 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2B.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM3TT2B.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM3TT2B.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm3Rounds.step_sm3tt2b x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT2B.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd
  · exact CryptoSm3Rounds.step_sm3tt2b x.rm x.imm2 x.rn x.rd
      (Forms.Crypto.SM3TT2B.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd

public theorem step_sm4e_form : Forms.Crypto.SM4E.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM4E.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM4E.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM4E.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM4E.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm4.step_sm4e x.rn x.rd
      (Forms.Crypto.SM4E.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoSm4.step_sm4e x.rn x.rd
      (Forms.Crypto.SM4E.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_sm4ekey_form : Forms.Crypto.SM4EKEY.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM4EKEY.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM4EKEY.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM4EKEY.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM4EKEY.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SM4EKEY.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SM4EKEY.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSm4.step_sm4ekey x.rm x.rn x.rd
      (Forms.Crypto.SM4EKEY.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSm4.step_sm4ekey x.rm x.rn x.rd
      (Forms.Crypto.SM4EKEY.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_xar_form : Forms.Crypto.XAR.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.XAR.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.XAR.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have himm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.XAR.encode x) 10 6 = x.imm6 := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.XAR.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 6 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.XAR.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.XAR.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.XAR.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.XAR.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha3.step_xar x.rm x.imm6 x.rn x.rd
      (Forms.Crypto.XAR.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd
  · exact CryptoSha3.step_xar x.rm x.imm6 x.rn x.rd
      (Forms.Crypto.XAR.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm himm hrn hrd

end IsaWitness.Release.FormsStep.CryptoC
