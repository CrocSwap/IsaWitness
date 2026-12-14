/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial

/-! # `Release.FormsStep.ScalarFpBasicA`: `FormData.Step` for Move/Sign/Compare (9 forms, D1078) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpBasicA
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

local macro "solve_effects" : tactic => `(tactic|
  repeat (first
    | exact effectsEq_pure _
    | exact effectsEq_alternate
    | exact effectsEq_ask_aarch32
    | exact effectsEq_ask_streaming
    | exact effectsEq_ask_fullA64
    | exact effectsEq_markUnderflow
    | exact effectsEq_markTinyRound _
    | exact effectsEq_sample _ _ _ _ _
    | exact effectsEq_signal _ _
    | exact effectsEq_raise _
    | apply effectsEq_bind
    | apply effectsEq_seqRight
    | apply effectsEq_map
    | apply effectsEq_bump
    | apply effectsEq_ite
    | apply effectsEq_dite
    | apply effectsEq_prod_cases
    | apply effectsEq_option_cases
    | intro _))

private theorem signProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    (neg : Bool) (fmt : Forms.ScalarFP.Format) (d n : Fin 32) :
    Forms.ScalarFP.Sign.program real neg fmt d n =
    ScalarFpSign.program real neg (toFormat fmt) d n := by
  cases fmt <;> (
    unfold Forms.ScalarFP.Sign.program ScalarFpSign.program
    apply calculation_eq _ d d _ _ rfl
    intro op ctrl
    unfold Forms.ScalarFP.Sign.value ScalarFpSign.value toFormat
    solve_effects
    all_goals exact unpackWithExceptions_eq _ _ _ _)

private theorem compareVal_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (a b : BitVec fmt.bits) (signalAll : Bool) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.Compare.value (real := real) fmt a b signalAll fpcr)
      (ScalarFpCompare.value (real := real) (toFormat fmt)
        (by cases fmt <;> exact a) (by cases fmt <;> exact b) signalAll fpcr) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.Compare.value ScalarFpCompare.value
      Forms.ScalarFP.Compare.result ScalarFpCompare.result toFormat
    solve_effects
    all_goals first
      | exact unpack_eq _ _ _
      | exact processDenorms_eq _ _ _ _)

private theorem compareCalc_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (n m : Fin 32) (compareZero signalAll : Bool)
    (sample : Option Bool) :
    Forms.ScalarFP.Compare.calculate (real := real) fmt n m compareZero signalAll sample =
    ScalarFpCompare.calculate (real := real) (toFormat fmt) n m compareZero signalAll sample := by
  cases fmt <;> (
    unfold Forms.ScalarFP.Compare.calculate ScalarFpCompare.calculate toFormat
    apply congrArg (Prog.peek _); funext a
    cases compareZero <;> (
      unfold Forms.ScalarFP.Compare.operand ScalarFpCompare.operand
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      apply congrArg (Prog.peek _); funext b
      rw [show Forms.ScalarFP.fpcrAt = FpKit.fpcrAt from rfl]
      apply congrArg (Prog.peek FpKit.fpcrAt); funext fpcr
      rw [show Forms.ScalarFP.Compare.finish sample = ScalarFpCompare.finishCmp sample from by
        cases sample <;> rfl]
      exact compareVal_eq _ a b signalAll fpcr _))

private def toSelection : Forms.ScalarFP.Compare.Selection → ScalarFpCompare.Selection
  | .uncond z => .uncond z
  | .cond c f => .cond c f

private theorem compareProg_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (kind : Forms.ScalarFP.Compare.Selection) (fmt : Forms.ScalarFP.Format)
    (n m : Fin 32) (signalAll : Bool) :
    Forms.ScalarFP.Compare.program (real := real) kind fmt n m signalAll =
    ScalarFpCompare.program (real := real) (toSelection kind) (toFormat fmt) n m signalAll := by
  cases kind with
  | uncond z =>
    unfold Forms.ScalarFP.Compare.program ScalarFpCompare.program toSelection
    exact congrArg IsaWitness.Std.SimdAccess.checkFpen (compareCalc_eq fmt n m z signalAll none)
  | cond c f =>
    unfold Forms.ScalarFP.Compare.program ScalarFpCompare.program toSelection
    apply congrArg IsaWitness.Std.SimdAccess.checkFpen
    apply congrArg (Prog.bump 669)
    rw [compareCalc_eq fmt n m false signalAll (some true)]
    rfl

public theorem step_fcsel_form : Forms.ScalarFP.Fcsel.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcsel.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcsel.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fcsel.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcsel.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fcsel.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcsel.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_cond : fld (Forms.ScalarFP.Fcsel.encode x) 12 4 = x.cond := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcsel.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcsel.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcsel.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fcsel.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcsel.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases eod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fcsel x.ftype x.rm x.cond x.rn x.rd
      (Forms.ScalarFP.Fcsel.encode x) pc s _ ready hb hmask h_ftype h_rm h_cond h_rn h_rd
    rw [h]
    cases x with | mk ftype rm cond rn rd =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;> rfl)

public theorem step_fmovImm_form : Forms.ScalarFP.FmovImm.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.FmovImm.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.FmovImm.data rfl x
  have h_ftype : fld (Forms.ScalarFP.FmovImm.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovImm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_imm : fld (Forms.ScalarFP.FmovImm.encode x) 13 8 = x.imm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovImm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.FmovImm.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.FmovImm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases eod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmovImm x.ftype x.imm x.rd
      (Forms.ScalarFP.FmovImm.encode x) pc s _ ready hb hmask h_ftype h_imm h_rd
    rw [h]
    cases x with | mk ftype imm rd =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;> rfl)

public theorem step_fmov_form : Forms.ScalarFP.Fmov.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fmov.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fmov.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fmov.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmov.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fmov.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmov.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fmov.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fmov.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases eod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmov x.ftype x.rn x.rd
      (Forms.ScalarFP.Fmov.encode x) pc s _ ready hb hmask h_ftype h_rn h_rd
    rw [h]
    cases x with | mk ftype rn rd =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;> rfl)

public theorem step_fabs_form : Forms.ScalarFP.Fabs.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fabs.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fabs.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fabs.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fabs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fabs.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fabs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fabs.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fabs.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fabs real _ pc (Forms.ScalarFP.Fabs.encode x) x.ftype x.rn x.rd
      s ready hb hmask h_ftype h_rn h_rd
    rw [h]
    cases x with | mk ftype rn rd =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpSign.signBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fabs.body, Forms.ScalarFP.Fabs.valid, Forms.ScalarFP.Fabs.invalid,
        Forms.ScalarFP.Format.select, FpKit.Format.select,
        signProg_eq, toFormat] <;> rfl)

public theorem step_fneg_form : Forms.ScalarFP.Fneg.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fneg.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fneg.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fneg.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fneg.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fneg.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fneg.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.Fneg.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fneg.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fneg real _ pc (Forms.ScalarFP.Fneg.encode x) x.ftype x.rn x.rd
      s ready hb hmask h_ftype h_rn h_rd
    rw [h]
    cases x with | mk ftype rn rd =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpSign.signBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fneg.body, Forms.ScalarFP.Fneg.valid, Forms.ScalarFP.Fneg.invalid,
        Forms.ScalarFP.Format.select, FpKit.Format.select,
        signProg_eq, toFormat] <;> rfl)

public theorem step_fcmp_form : Forms.ScalarFP.Fcmp.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcmp.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcmp.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fcmp.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fcmp.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcmp.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_zero : fld (Forms.ScalarFP.Fcmp.encode x) 3 1 = x.zero := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fcmp real _ pc (Forms.ScalarFP.Fcmp.encode x) x.ftype x.rm x.rn x.zero
      s ready hb hmask h_ftype h_rm h_rn h_zero
    rw [h]
    cases x with | mk ftype rm rn zero =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpCompare.cmpBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fcmp.body, Forms.ScalarFP.Fcmp.valid, Forms.ScalarFP.Fcmp.invalid,
        Forms.ScalarFP.Fcmp.selection, Forms.ScalarFP.Format.select, FpKit.Format.select,
        compareProg_eq, toSelection, toFormat] <;> rfl)

public theorem step_fcmpe_form : Forms.ScalarFP.Fcmpe.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fcmpe.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fcmpe.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fcmpe.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fcmpe.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fcmpe.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_zero : fld (Forms.ScalarFP.Fcmpe.encode x) 3 1 = x.zero := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fcmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fcmpe real _ pc (Forms.ScalarFP.Fcmpe.encode x) x.ftype x.rm x.rn x.zero
      s ready hb hmask h_ftype h_rm h_rn h_zero
    rw [h]
    cases x with | mk ftype rm rn zero =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpCompare.cmpBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fcmpe.body, Forms.ScalarFP.Fcmpe.valid, Forms.ScalarFP.Fcmpe.invalid,
        Forms.ScalarFP.Fcmpe.selection, Forms.ScalarFP.Format.select, FpKit.Format.select,
        compareProg_eq, toSelection, toFormat] <;> rfl)

public theorem step_fccmp_form : Forms.ScalarFP.Fccmp.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fccmp.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fccmp.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fccmp.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fccmp.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_cond : fld (Forms.ScalarFP.Fccmp.encode x) 12 4 = x.cond := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fccmp.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_nzcv : fld (Forms.ScalarFP.Fccmp.encode x) 0 4 = x.nzcv := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmp.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fccmp real _ pc (Forms.ScalarFP.Fccmp.encode x) x.ftype x.rm x.cond x.rn x.nzcv
      s ready hb hmask h_ftype h_rm h_cond h_rn h_nzcv
    rw [h]
    cases x with | mk ftype rm cond rn nzcv =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpCompare.cmpBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fccmp.body, Forms.ScalarFP.Fccmp.valid, Forms.ScalarFP.Fccmp.invalid,
        Forms.ScalarFP.Fccmp.selection, Forms.ScalarFP.Format.select, FpKit.Format.select,
        compareProg_eq, toSelection, toFormat] <;> rfl)

public theorem step_fccmpe_form : Forms.ScalarFP.Fccmpe.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.Fccmpe.data]
  intro c hc real _ x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.Fccmpe.data rfl x
  have h_ftype : fld (Forms.ScalarFP.Fccmpe.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.Fccmpe.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_cond : fld (Forms.ScalarFP.Fccmpe.encode x) 12 4 = x.cond := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.Fccmpe.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_nzcv : fld (Forms.ScalarFP.Fccmpe.encode x) 0 4 = x.nzcv := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.Fccmpe.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fccmpe real _ pc (Forms.ScalarFP.Fccmpe.encode x) x.ftype x.rm x.cond x.rn x.nzcv
      s ready hb hmask h_ftype h_rm h_cond h_rn h_nzcv
    rw [h]
    cases x with | mk ftype rm cond rn nzcv =>
    rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
      simp only [ScalarFpCompare.cmpBody, Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
        Forms.ScalarFP.Fccmpe.body, Forms.ScalarFP.Fccmpe.valid, Forms.ScalarFP.Fccmpe.invalid,
        Forms.ScalarFP.Fccmpe.selection, Forms.ScalarFP.Format.select, FpKit.Format.select,
        compareProg_eq, toSelection, toFormat] <;> rfl)

end IsaWitness.Release.FormsStep.ScalarFpBasicA
