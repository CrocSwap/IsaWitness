/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepCrypto
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.Crypto: `FormData.Step` for all 32 Crypto forms (D1073) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.CryptoA
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

private theorem bit1_cases (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases h with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

private theorem bit2_cases (v : BitVec 2) : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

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

public theorem step_aesd_form : Forms.Crypto.AESD.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESD.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESD.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESD.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESD.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoAes.step_aesd x.rn x.rd
      (Forms.Crypto.AESD.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoAes.step_aesd x.rn x.rd
      (Forms.Crypto.AESD.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_aese_form : Forms.Crypto.AESE.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESE.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESE.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESE.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESE.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoAes.step_aese x.rn x.rd
      (Forms.Crypto.AESE.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoAes.step_aese x.rn x.rd
      (Forms.Crypto.AESE.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_aesimc_form : Forms.Crypto.AESIMC.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESIMC.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESIMC.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESIMC.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESIMC.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoAes.step_aesimc x.rn x.rd
      (Forms.Crypto.AESIMC.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoAes.step_aesimc x.rn x.rd
      (Forms.Crypto.AESIMC.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_aesmc_form : Forms.Crypto.AESMC.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESMC.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESMC.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.AESMC.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.AESMC.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoAes.step_aesmc x.rn x.rd
      (Forms.Crypto.AESMC.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoAes.step_aesmc x.rn x.rd
      (Forms.Crypto.AESMC.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_bcax_form : Forms.Crypto.BCAX.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.BCAX.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.BCAX.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hra : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.BCAX.encode x) 10 5 = x.ra := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.BCAX.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.BCAX.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.BCAX.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.BCAX.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.BCAX.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha3.step_bcax x.rm x.ra x.rn x.rd
      (Forms.Crypto.BCAX.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd
  · exact CryptoSha3.step_bcax x.rm x.ra x.rn x.rd
      (Forms.Crypto.BCAX.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd

public theorem step_eor3_form : Forms.Crypto.EOR3.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.EOR3.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.EOR3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hra : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.EOR3.encode x) 10 5 = x.ra := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.EOR3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.EOR3.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.EOR3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.EOR3.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.EOR3.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha3.step_eor3 x.rm x.ra x.rn x.rd
      (Forms.Crypto.EOR3.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd
  · exact CryptoSha3.step_eor3 x.rm x.ra x.rn x.rd
      (Forms.Crypto.EOR3.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hra hrn hrd

private theorem pmull_productStep_eq (esize : Nat) (a b : BitVec 64) (i : Nat) (r : BitVec 128) :
    Forms.Crypto.Pmull.productStep esize a b i r = CryptoPmull.productStep esize a b i r := rfl

private theorem pmull_fold_eq (esize lanes : Nat) (a b : BitVec 64) :
    List.foldl (fun v i => (Forms.Crypto.Pmull.productStep esize a b i v).2.2) 0
      (List.range' 0 lanes) =
    List.foldl (fun v i => (CryptoPmull.productStep esize a b i v).2.2) 0
      (List.range' 0 lanes) := by
  simp only [pmull_productStep_eq]

private theorem pmull_prog_eq (x : Forms.Crypto.PMULL.Fields) :
    Forms.Crypto.PMULL.exec.prog x =
      CryptoPmull.pmullProg x.size x.high x.rd x.rn x.rm := by
  rcases x with ⟨high, size, rm, rn, rd⟩
  rcases bit1_cases high with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp only [Forms.Crypto.PMULL.exec, Forms.Crypto.PMULL.baseExec, Forms.Crypto.PMULL.wideExec,
      Forms.Impl.FeatureProgram.wrap, Forms.Impl.VectorResult.execSpec, CryptoPmull.pmullProg,
      Forms.Crypto.PMULL.width, Forms.Crypto.PMULL.result, Forms.Crypto.PMULL.high,
      Forms.Crypto.PMULL.srcN, Forms.Crypto.PMULL.srcM, Forms.Crypto.Pmull.value,
      CryptoPmull.pmullValue, Forms.Crypto.Pmull.math, CryptoPmull.math,
      Forms.Crypto.Pmull.ElementWidth.bits, Forms.Crypto.Pmull.ElementWidth.lanes,
      CryptoPmull.ElementWidth.bits, CryptoPmull.ElementWidth.lanes,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, pmull_fold_eq]
    try rfl

public theorem step_pmull_form : Forms.Crypto.PMULL.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hq : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.PMULL.encode x) 30 1 = x.high := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.PMULL.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hsize : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.PMULL.encode x) 22 2 = x.size := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.PMULL.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.PMULL.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.PMULL.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.PMULL.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.PMULL.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.PMULL.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.PMULL.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hmask := IsaWitness.Forms.Export.encode_mask _ _ rfl x
  have hprog := pmull_prog_eq x
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · have h := CryptoPmull.step_pmull x.high x.size x.rm x.rn x.rd
      (Forms.Crypto.PMULL.encode x) pc s false ready hb hmask hq hsize hrm hrn hrd
    rw [← hprog] at h; exact h
  · have h := CryptoPmull.step_pmull x.high x.size x.rm x.rn x.rd
      (Forms.Crypto.PMULL.encode x) pc s true ready hb hmask hq hsize hrm hrn hrd
    rw [← hprog] at h; exact h

public theorem step_rax1_form : Forms.Crypto.RAX1.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.RAX1.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.RAX1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.RAX1.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.RAX1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.RAX1.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.RAX1.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha3.step_rax1 x.rm x.rn x.rd
      (Forms.Crypto.RAX1.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha3.step_rax1 x.rm x.rn x.rd
      (Forms.Crypto.RAX1.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha1c_form : Forms.Crypto.SHA1C.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1C.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1C.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1C.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1C.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1C.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1C.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1c x.rm x.rn x.rd
      (Forms.Crypto.SHA1C.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha1.step_sha1c x.rm x.rn x.rd
      (Forms.Crypto.SHA1C.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

public theorem step_sha1h_form : Forms.Crypto.SHA1H.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1H.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1H.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1H.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1h x.rn x.rd
      (Forms.Crypto.SHA1H.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd
  · exact CryptoSha1.step_sha1h x.rn x.rd
      (Forms.Crypto.SHA1H.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrn hrd

public theorem step_sha1m_form : Forms.Crypto.SHA1M.data.Step := by
  intro c hc real _ x pc s ready hctx
  have hrm : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1M.encode x) 16 5 = x.rm := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1M.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrn : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1M.encode x) 5 5 = x.rn := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1M.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hrd : IsaWitness.ModelIface.Decode.SimdRouting.fld
      (Forms.Crypto.SHA1M.encode x) 0 5 = x.rd := by
    rw [fld_eq_extract]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [
      Forms.Crypto.SHA1M.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  rcases bti_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact CryptoSha1.step_sha1m x.rm x.rn x.rd
      (Forms.Crypto.SHA1M.encode x) pc s false ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd
  · exact CryptoSha1.step_sha1m x.rm x.rn x.rd
      (Forms.Crypto.SHA1M.encode x) pc s true ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x) hrm hrn hrd

end IsaWitness.Release.FormsStep.CryptoA
