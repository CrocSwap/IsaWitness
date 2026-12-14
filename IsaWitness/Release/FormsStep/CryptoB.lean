/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepCrypto
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.Crypto: `FormData.Step` for all 32 Crypto forms (D1073) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.CryptoB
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

public theorem step_sha1p_form : Forms.Crypto.SHA1P.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1P.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1P.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1P.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1P.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1P.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1P.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1p x.rm x.rn x.rd
      (Forms.Crypto.SHA1P.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha1.step_sha1p x.rm x.rn x.rd
      (Forms.Crypto.SHA1P.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha1su0_form : Forms.Crypto.SHA1SU0.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1SU0.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1SU0.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1SU0.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1su0 x.rm x.rn x.rd
      (Forms.Crypto.SHA1SU0.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha1.step_sha1su0 x.rm x.rn x.rd
      (Forms.Crypto.SHA1SU0.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha1su1_form : Forms.Crypto.SHA1SU1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1SU1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1SU1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1su1 x.rn x.rd
      (Forms.Crypto.SHA1SU1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoSha1.step_sha1su1 x.rn x.rd
      (Forms.Crypto.SHA1SU1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_sha256h_form : Forms.Crypto.SHA256H.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha256.step_sha256h x.rm x.rn x.rd
      (Forms.Crypto.SHA256H.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha256.step_sha256h x.rm x.rn x.rd
      (Forms.Crypto.SHA256H.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha256h2_form : Forms.Crypto.SHA256H2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256H2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha256.step_sha256h2 x.rm x.rn x.rd
      (Forms.Crypto.SHA256H2.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha256.step_sha256h2 x.rm x.rn x.rd
      (Forms.Crypto.SHA256H2.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha256su0_form : Forms.Crypto.SHA256SU0.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256SU0.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256SU0.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha256.step_sha256su0 x.rn x.rd
      (Forms.Crypto.SHA256SU0.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoSha256.step_sha256su0 x.rn x.rd
      (Forms.Crypto.SHA256SU0.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_sha256su1_form : Forms.Crypto.SHA256SU1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256SU1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256SU1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA256SU1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA256SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha256.step_sha256su1 x.rm x.rn x.rd
      (Forms.Crypto.SHA256SU1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha256.step_sha256su1 x.rm x.rn x.rd
      (Forms.Crypto.SHA256SU1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha512h_form : Forms.Crypto.SHA512H.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha512.step_sha512h x.rm x.rn x.rd
      (Forms.Crypto.SHA512H.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha512.step_sha512h x.rm x.rn x.rd
      (Forms.Crypto.SHA512H.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha512h2_form : Forms.Crypto.SHA512H2.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H2.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H2.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512H2.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512H2.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha512.step_sha512h2 x.rm x.rn x.rd
      (Forms.Crypto.SHA512H2.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha512.step_sha512h2 x.rm x.rn x.rd
      (Forms.Crypto.SHA512H2.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha512su0_form : Forms.Crypto.SHA512SU0.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512SU0.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512SU0.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512SU0.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha512.step_sha512su0 x.rn x.rd
      (Forms.Crypto.SHA512SU0.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoSha512.step_sha512su0 x.rn x.rd
      (Forms.Crypto.SHA512SU0.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_sha512su1_form : Forms.Crypto.SHA512SU1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512SU1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512SU1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA512SU1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA512SU1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha512.step_sha512su1 x.rm x.rn x.rd
      (Forms.Crypto.SHA512SU1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha512.step_sha512su1 x.rm x.rn x.rd
      (Forms.Crypto.SHA512SU1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

end IsaWitness.Release.FormsStep.CryptoB
