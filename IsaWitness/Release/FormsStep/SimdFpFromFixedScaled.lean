/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

/-! # `Release.FormsStep.SimdFpFromFixedScaled`:
    `FormData.Step` for 4 SimdFp ScaledFromFixed forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.SimdFpFromFixedScaled
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

private theorem nat32_cases (i : Nat) (hi : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by
  omega

private theorem scvtfVec_immh_ne
    (x : Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Fields) :
    x.immh ≠ 0#4 := by
  rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
  intro h0
  dsimp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Fields.immh] at h0
  subst h0
  apply hprop
  dsimp only [Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases nat32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_and, BitVec.getLsbD_append,
      ↓reduceIte, Nat.reduceSub, Bool.and_false, Bool.and_true] <;>
      (first | rfl | exact Bool.and_false _)

private theorem ucvtfVec_immh_ne
    (x : Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Fields) :
    x.immh ≠ 0#4 := by
  rcases x with ⟨⟨q, immh, immb, rn, rd⟩, hprop⟩
  intro h0
  dsimp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Fields.immh] at h0
  subst h0
  apply hprop
  dsimp only [Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases nat32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_and, BitVec.getLsbD_append,
      ↓reduceIte, Nat.reduceSub, Bool.and_false, Bool.and_true] <;>
      (first | rfl | exact Bool.and_false _)

public theorem step_SimdScaledFromFixed_ScvtfScalar :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data rfl x
  have h_immh : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_fix_sisd real _ pc
      (Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.encode x)
      x.immh x.immb x.rn x.rd s ready hb hmask h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.body, Case.ofLawful,
      Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.dst,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdScaled_converted_eq real _ _ _ _ _ _ _ _))

public theorem step_SimdScaledFromFixed_ScvtfVector :
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immh : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ne := scvtfVec_immh_ne x
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_scvtf_fix_simd real _ pc
      (Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.encode x)
      x.immh x.immb x.rn x.rd x.q s ready hb hmask h_immh h_ne h_immb h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body, Case.ofLawful,
      Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.dst,
      Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdScaled_converted_eq real _ _ _ _ _ _ _ _))

public theorem step_SimdScaledFromFixed_UcvtfScalar :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data rfl x
  have h_immh : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_fix_sisd real _ pc
      (Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.encode x)
      x.immh x.immb x.rn x.rd s ready hb hmask h_immh h_immb h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.body, Case.ofLawful,
      Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.dst,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdScaled_converted_eq real _ _ _ _ _ _ _ _))

public theorem step_SimdScaledFromFixed_UcvtfVector :
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data rfl x
  have h_q : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x) 30 1 = x.q := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immh : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x) 19 4 = x.immh := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_immb : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x) 16 3 = x.immb := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.Raw.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ne := ucvtfVec_immh_ne x
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := SimdFpFromFixed.step_ucvtf_fix_simd real _ pc
      (Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.encode x)
      x.immh x.immb x.rn x.rd x.q s ready hb hmask h_immh h_ne h_immb h_q h_rn h_rd
    rw [h]; congr 1; symm
    dsimp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.body, Case.ofLawful,
      Forms.Impl.BtiStep.decodePrefix, Forms.Impl.BtiStep.bumps, List.foldr,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.dst,
      Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.src]
    simp only [hlaw, ↓reduceDIte]
    exact congrArg (Prog.setRegs _ _) (simdScaled_converted_eq real _ _ _ _ _ _ _ _))

end IsaWitness.Release.FormsStep.SimdFpFromFixedScaled
