/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvPrecBridge

/-! # `Release.FormsStep.ScalarFpPrecMisc`:
    `FormData.Step` for the final 7 ScalarFP forms:
    `Fcvt`, `Fcvtl`, `Fcvtn`, `FcvtxnScalar`, `FcvtxnVector`, `Fjcvtzs`, `FmovGen` (D1111/D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpPrecMisc
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.ScalarFpConvPrecBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

private theorem fcvt_nb (x : Forms.ScalarFP.Fcvt.Fields) :
    fld (Forms.ScalarFP.Fcvt.encode x) 10 22 ≠ 497872#22 := by
  intro heq
  apply x.property
  have h1 : BitVec.extractLsb' 10 22 (Forms.ScalarFP.Fcvt.Raw.encode x.val) = 497872#22 := heq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 10
  · have hmask : (4294966272#32).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
          i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hval : (509820928#32).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
          i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [BitVec.getLsbD_and, hmask, Bool.and_false, hval]
  · have hmask : (4294966272#32).getLsbD i = true := by
      have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
          i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
          i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hget := congrArg (fun bv : BitVec 22 => bv.getLsbD (i - 10)) h1
    rw [BitVec.getLsbD_extractLsb'] at hget
    have hlt22 : i - 10 < 22 := by omega
    simp only [hlt22, decide_true, Bool.true_and, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at hget
    rw [BitVec.getLsbD_and, hmask, Bool.and_true, hget]
    have : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
        i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
        i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem step_Fcvt : Forms.ScalarFP.Fcvt.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvt.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvt.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fcvt.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvt.encode,
      Forms.ScalarFP.Fcvt.Raw.encode, extract_append_lo, extract_append_hi, extract_self,
      Nat.reduceSub]
  have h_opc : fld (Forms.ScalarFP.Fcvt.encode x) 15 2 = x.opc := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvt.encode,
      Forms.ScalarFP.Fcvt.Raw.encode, extract_append_lo, extract_append_hi, extract_self,
      Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvt.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvt.encode,
      Forms.ScalarFP.Fcvt.Raw.encode, extract_append_lo, extract_append_hi, extract_self,
      Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvt.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvt.encode,
      Forms.ScalarFP.Fcvt.Raw.encode, extract_append_lo, extract_append_hi, extract_self,
      Nat.reduceSub]
  have hnb := fcvt_nb x
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpPrecision.step_fcvt real _ pc (Forms.ScalarFP.Fcvt.encode x)
      x.ftype x.opc x.rn x.rd s ready hb hmask hnb h_ftype h_opc h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvt.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.Fcvt.tail, Forms.ScalarFP.Fcvt.valid, Forms.ScalarFP.Fcvt.invalid,
      Forms.ScalarFP.Fcvt.formats, Forms.ScalarFP.Fcvt.dst, Forms.ScalarFP.Fcvt.src,
      ScalarFpPrecision.fcvtBody, ScalarFpPrecision.fcvtFormats, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    rcases ScalarFpKit.bit2_cases x.ftype with hft | hft | hft | hft <;>
      rcases ScalarFpKit.bit2_cases x.opc with hop | hop | hop | hop <;>
      simp (config := {decide := true}) only [hft, hop, Forms.ScalarFP.Format.select,
        FpKit.Format.select, Option.bind, Forms.ScalarFP.Format.bits, FpKit.Format.bits,
        pure, ↓reduceIte, prec_program_eq] <;> rfl)

public theorem step_Fcvtl : Forms.ScalarFP.Fcvtl.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtl.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtl.data rfl x
  have h_q : fld (Forms.ScalarFP.Fcvtl.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtl.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.Fcvtl.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtl.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtl.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtl.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtl.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtl.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpPrecision.step_fcvtl real _ pc (Forms.ScalarFP.Fcvtl.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtl.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.Fcvtl.tail, Forms.ScalarFP.Fcvtl.layout, Forms.ScalarFP.Fcvtl.high,
      Forms.ScalarFP.Fcvtl.dst, Forms.ScalarFP.Fcvtl.src,
      ScalarFpPrecision.fcvtlBody, ScalarFpPrecision.widenLayout]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz <;>
      simp (config := {decide := true}) only [hsz, ↓reduceIte, simdWiden_program_eq] <;> rfl)

public theorem step_Fcvtn : Forms.ScalarFP.Fcvtn.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcvtn.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcvtn.data rfl x
  have h_q : fld (Forms.ScalarFP.Fcvtn.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtn.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.Fcvtn.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtn.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcvtn.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtn.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcvtn.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcvtn.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpPrecision.step_fcvtn real _ pc (Forms.ScalarFP.Fcvtn.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fcvtn.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.Fcvtn.tail, Forms.ScalarFP.Fcvtn.layout, Forms.ScalarFP.Fcvtn.high,
      Forms.ScalarFP.Fcvtn.dst, Forms.ScalarFP.Fcvtn.src,
      ScalarFpPrecision.fcvtnBody, ScalarFpPrecision.narrowLayout]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz <;>
      simp (config := {decide := true}) only [hsz, ↓reduceIte, simdNarrow_program_eq] <;> rfl)

public theorem step_FcvtxnScalar : Forms.ScalarFP.FcvtxnScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtxnScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtxnScalar.data rfl x
  have h_sz : fld (Forms.ScalarFP.FcvtxnScalar.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtxnScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtxnScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpPrecision.step_fcvtxn_sisd real _ pc (Forms.ScalarFP.FcvtxnScalar.encode x)
      x.sz x.rn x.rd s ready hb hmask h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtxnScalar.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.FcvtxnScalar.tail, Forms.ScalarFP.FcvtxnScalar.valid,
      Forms.ScalarFP.SimdOddNarrowForms.invalid,
      Forms.ScalarFP.FcvtxnScalar.dst, Forms.ScalarFP.FcvtxnScalar.src,
      ScalarFpPrecision.fcvtxnBody, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz <;>
      simp (config := {decide := true}) only [hsz, ↓reduceIte, simdOddNarrow_program_eq] <;> rfl)

public theorem step_FcvtxnVector : Forms.ScalarFP.FcvtxnVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FcvtxnVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FcvtxnVector.data rfl x
  have h_q : fld (Forms.ScalarFP.FcvtxnVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_sz : fld (Forms.ScalarFP.FcvtxnVector.encode x) 22 1 = x.sz := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FcvtxnVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FcvtxnVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FcvtxnVector.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpPrecision.step_fcvtxn_simd real _ pc (Forms.ScalarFP.FcvtxnVector.encode x)
      x.q x.sz x.rn x.rd s ready hb hmask h_q h_sz h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FcvtxnVector.body,
      Case.ofLawful, Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.FcvtxnVector.tail, Forms.ScalarFP.FcvtxnVector.valid,
      Forms.ScalarFP.SimdOddNarrowForms.invalid,
      Forms.ScalarFP.FcvtxnVector.dst, Forms.ScalarFP.FcvtxnVector.src,
      ScalarFpPrecision.fcvtxnBody, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) ?_
    rcases ScalarFpKit.bit1_cases x.sz with hsz | hsz <;>
      simp (config := {decide := true}) only [hsz, ↓reduceIte, simdOddNarrow_program_eq] <;> rfl)

public theorem step_Fjcvtzs : Forms.ScalarFP.Fjcvtzs.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fjcvtzs.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fjcvtzs.data rfl x
  have h_rn : fld (Forms.ScalarFP.Fjcvtzs.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fjcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fjcvtzs.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fjcvtzs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpJsCvt.step_fjcvtzs real _ pc (Forms.ScalarFP.Fjcvtzs.encode x)
      x.rn x.rd s ready hb hmask h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.Fjcvtzs.body,
      Forms.ScalarFP.Fjcvtzs.accepted, Forms.ScalarFP.Fjcvtzs.rejected,
      Forms.ScalarFP.Fjcvtzs.decodeSites, Forms.ScalarFP.Fjcvtzs.src,
      ScalarFpJsCvt.body, ScalarFpJsCvt.decodeSites, FpKit.eodInvalid]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    rw [jsCvt_program_eq]; rfl)

public theorem step_FmovGen : Forms.ScalarFP.FmovGen.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FmovGen.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FmovGen.data rfl x
  have h_sf : fld (Forms.ScalarFP.FmovGen.encode x) 31 1 = x.sf := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ftype : fld (Forms.ScalarFP.FmovGen.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_r : fld (Forms.ScalarFP.FmovGen.encode x) 19 1 = x.r := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_o : fld (Forms.ScalarFP.FmovGen.encode x) 16 1 = x.o := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.FmovGen.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FmovGen.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovGen.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := ScalarFpFmovGen.step_fmovGen real _ pc (Forms.ScalarFP.FmovGen.encode x)
      x.sf x.ftype x.r x.o x.rn x.rd s ready hb hmask h_sf h_ftype h_r h_o h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.FmovGen.body,
      Case.ofLawful, Forms.ScalarFP.FmovGen.tail, Forms.ScalarFP.FmovGen.valid,
      Forms.ScalarFP.FmovGen.invalid, Forms.ScalarFP.FmovGen.sites,
      ScalarFpFmovGen0.body, ScalarFpFmovGen0.tail, ScalarFpFmovGen0.valid,
      ScalarFpFmovGen0.sites, FpKit.eodInvalid]
    simp only [hlaw, ↓reduceDIte]
    refine congrArg (Prog.setRegs _ _) (bumps_eq _ ?_)
    rcases ScalarFpKit.bit1_cases x.r with hr | hr <;>
      rcases ScalarFpKit.bit2_cases x.ftype with hft | hft | hft | hft <;>
      rcases ScalarFpKit.bit1_cases x.sf with hsf | hsf <;>
      simp (config := {decide := true}) only [hr, hft, hsf, ↓reduceIte, fmovGen_program_eq] <;> rfl)

end IsaWitness.Release.FormsStep.ScalarFpPrecMisc
