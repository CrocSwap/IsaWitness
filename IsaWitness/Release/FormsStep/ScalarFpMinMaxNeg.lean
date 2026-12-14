/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulDiv
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulAdd
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMinMax

/-! # ScalarFpMinMaxNeg: FormData.Step for 8 MinMax/NegArith forms -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace IsaWitness.Release.FormsStep.ScalarFpMinMaxNeg
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Export.FormsStepFp
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.ScalarFpBridgeMulDiv
open IsaWitness.Release.FormsStep.ScalarFpBridgeMulAdd
open IsaWitness.Release.FormsStep.ScalarFpBridgeMinMax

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

private theorem minmaxProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (minimum numeric : Bool) (d n m : Fin 32) :
    Forms.ScalarFP.MinMax.program (real := real) fmt minimum numeric d n m =
    ScalarFpMinMax.program (real := real) (toFormat fmt) minimum numeric d n m := by
  cases fmt <;> (
    unfold Forms.ScalarFP.MinMax.program ScalarFpMinMax.program
    apply calculation_eq _ d n _ _ rfl
    intro args ctrl; exact fpMaxMin_eq _ minimum numeric args.1 args.2 ctrl)

private theorem signVal_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (op : BitVec fmt.bits) (ctrl : BitVec 64) :
    ∀ k, (Forms.ScalarFP.Sign.value real true fmt op ctrl).lower k =
      (ScalarFpSign.value real true (toFormat fmt) (cast (by cases fmt <;> rfl) op) ctrl).lower
        (fun v => k (cast (by cases fmt <;> rfl) v)) := by
  cases fmt <;> (
    unfold Forms.ScalarFP.Sign.value ScalarFpSign.value toFormat
    dsimp only [cast_eq]
    show EffectsEq _ _
    solve_effects
    all_goals exact unpackWithExceptions_eq _ _ _ _)

private theorem negateProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (en : Bool) (op : BitVec fmt.bits)
    (k₁ : BitVec fmt.bits → Prog) (k₂ : BitVec (toFormat fmt).bits → Prog)
    (hk : ∀ v, k₁ v = k₂ (by cases fmt <;> exact v)) :
    Forms.ScalarFP.NegatedArithmetic.negateProg (real := real) fmt en op k₁ =
    ScalarFpNegArith.negateProg (real := real) (toFormat fmt) en
      (by cases fmt <;> exact op) k₂ := by
  cases fmt <;> cases en <;> (
    unfold Forms.ScalarFP.NegatedArithmetic.negateProg ScalarFpNegArith.negateProg toFormat
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    try exact hk op
    try (
      rw [show Forms.ScalarFP.fpcrAt = FpKit.fpcrAt from rfl]
      apply congrArg (Prog.peek FpKit.fpcrAt); funext ctrl
      rw [signVal_eq real _ op ctrl]; congr 1; funext v; exact hk v))

private theorem bodyProg_eq {α : Type} (src : Fin 32)
    (op₁ op₂ : IsaWitness.ModelIface.Model.Regs → α)
    (hop : op₁ = op₂) (c₁ c₂ : α → BitVec 64 → BitVec 128 → Prog)
    (hc : ∀ a ctrl seed, c₁ a ctrl seed = c₂ a ctrl seed) :
    Forms.ScalarFP.NegatedArithmetic.bodyProg src op₁ c₁ =
    ScalarFpNegArith.bodyProg src op₂ c₂ := by
  subst hop
  unfold Forms.ScalarFP.NegatedArithmetic.bodyProg ScalarFpNegArith.bodyProg
  apply congrArg IsaWitness.Std.SimdAccess.checkFpen
  apply congrArg (Prog.peek op₁); funext a
  rw [show Forms.ScalarFP.fpcrAt = FpKit.fpcrAt from rfl]
  apply congrArg (Prog.peek FpKit.fpcrAt); funext ctrl
  apply askMerging_eq; intro merge
  cases merge
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hc a ctrl 0#128
  · simp only [↓reduceIte]; apply congrArg (Prog.peek _); funext seed; exact hc a ctrl seed

private theorem fusedProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (negN negA : Bool) (d n m a : Fin 32) :
    Forms.ScalarFP.NegatedArithmetic.fusedProgram (real := real) fmt negN negA d n m a =
    ScalarFpNegArith.fusedProgram (real := real) (toFormat fmt) negN negA d n m a := by
  cases fmt <;> (
    unfold Forms.ScalarFP.NegatedArithmetic.fusedProgram ScalarFpNegArith.fusedProgram toFormat
    apply bodyProg_eq a _ _ rfl
    intro args ctrl seed
    unfold Forms.ScalarFP.NegatedArithmetic.fusedProgCore ScalarFpNegArith.fusedProgCore
    apply negateProg_eq real _ negA args.1; intro a'
    apply negateProg_eq real _ negN args.2.1; intro n'
    exact fpMulAdd_eq _ a' n' args.2.2 ctrl true _)

private theorem nmulProg_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (d n m : Fin 32) :
    Forms.ScalarFP.NegatedArithmetic.mulProgram (real := real) fmt d n m =
    ScalarFpNegArith.mulProgram (real := real) (toFormat fmt) d n m := by
  cases fmt <;> (
    unfold Forms.ScalarFP.NegatedArithmetic.mulProgram ScalarFpNegArith.mulProgram toFormat
    apply bodyProg_eq n _ _ rfl
    intro args ctrl seed
    unfold Forms.ScalarFP.NegatedArithmetic.mulProgCore ScalarFpNegArith.mulProgCore
    rw [fpMul_eq _ args.1 args.2 ctrl]
    apply congrArg (FpEffects.Effects.lower _); funext out
    dsimp only
    first
      | apply negateProg_eq real .half true out
      | apply negateProg_eq real .single true out
      | apply negateProg_eq real .double true out
    intro v; rfl)

private theorem fld_eq_extractLsb' (w : BitVec 32) (lo n : Nat) :
    fld w lo n = BitVec.extractLsb' lo n w := rfl

private theorem minmaxBody_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (bti minimum numeric : Bool) (ftype : BitVec 2) (d n m : Fin 32) :
    ScalarFpMinMax.minmaxBody bti site ftype
      (fun fmt => ScalarFpMinMax.program (real := real) fmt minimum numeric d n m) =
    Forms.ScalarFP.MinMax.scalarProg real site bti minimum numeric ftype d n m := by
  rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
    simp only [ScalarFpMinMax.minmaxBody, Forms.ScalarFP.MinMax.scalarProg,
      Forms.ScalarFP.MinMax.accept, FpKit.Format.select, Forms.ScalarFP.Format.select,
      FpKit.eodInvalid, BitVec.toNat_ofNat, Nat.reduceMod, minmaxProg_eq, toFormat] <;> rfl

private theorem selectProgram_eq (bti : Bool) (ftype : BitVec 2)
    (p₁ : Forms.ScalarFP.Format → Prog) (p₂ : FpKit.Format → Prog)
    (hp : ∀ fmt, p₁ fmt = p₂ (toFormat fmt)) :
    ScalarFpArith.arithBody bti ftype p₂ =
    Forms.ScalarFP.NegatedArithmetic.selectProgram bti ftype
      (fun fmt => IsaWitness.Std.EodCases.eodW bti (p₁ fmt)) := by
  rcases bit2_cases ftype with rfl | rfl | rfl | rfl <;>
    simp only [ScalarFpArith.arithBody, Forms.ScalarFP.NegatedArithmetic.selectProgram,
      Forms.ScalarFP.NegatedArithmetic.reject, FpKit.Format.select, Forms.ScalarFP.Format.select,
      FpKit.eodInvalid, BitVec.toNat_ofNat, Nat.reduceMod, hp, toFormat] <;> rfl

public theorem step_fmax_form : Forms.ScalarFP.MinMax.Fmax.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.MinMax.Fmax.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.MinMax.Fmax.data rfl x
  have h_ftype : fld (Forms.ScalarFP.MinMax.Fmax.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmax.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.MinMax.Fmax.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmax.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.MinMax.Fmax.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmax.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.MinMax.Fmax.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmax.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmax real _ pc (Forms.ScalarFP.MinMax.Fmax.encode x) x.ftype x.rm x.rn
      x.rd s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.MinMax.Fmax.body,
      Forms.ScalarFP.MinMax.Fmax.tail, Forms.ScalarFP.MinMax.Fmax.dst,
      Forms.ScalarFP.MinMax.Fmax.src, Forms.ScalarFP.MinMax.Fmax.other,
      Case.ofLawful, dif_pos hlaw, minmaxBody_eq]; rfl)

public theorem step_fmaxnm_form : Forms.ScalarFP.MinMax.Fmaxnm.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.MinMax.Fmaxnm.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.MinMax.Fmaxnm.data rfl x
  have h_ftype : fld (Forms.ScalarFP.MinMax.Fmaxnm.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmaxnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.MinMax.Fmaxnm.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmaxnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.MinMax.Fmaxnm.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmaxnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.MinMax.Fmaxnm.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmaxnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmaxnm real _ pc (Forms.ScalarFP.MinMax.Fmaxnm.encode x) x.ftype x.rm x.rn
      x.rd s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.MinMax.Fmaxnm.body,
      Forms.ScalarFP.MinMax.Fmaxnm.tail, Forms.ScalarFP.MinMax.Fmaxnm.dst,
      Forms.ScalarFP.MinMax.Fmaxnm.src, Forms.ScalarFP.MinMax.Fmaxnm.other,
      Case.ofLawful, dif_pos hlaw, minmaxBody_eq]; rfl)

public theorem step_fmin_form : Forms.ScalarFP.MinMax.Fmin.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.MinMax.Fmin.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.MinMax.Fmin.data rfl x
  have h_ftype : fld (Forms.ScalarFP.MinMax.Fmin.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmin.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.MinMax.Fmin.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmin.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.MinMax.Fmin.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmin.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.MinMax.Fmin.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fmin.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmin real _ pc (Forms.ScalarFP.MinMax.Fmin.encode x) x.ftype x.rm x.rn
      x.rd s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.MinMax.Fmin.body,
      Forms.ScalarFP.MinMax.Fmin.tail, Forms.ScalarFP.MinMax.Fmin.dst,
      Forms.ScalarFP.MinMax.Fmin.src, Forms.ScalarFP.MinMax.Fmin.other,
      Case.ofLawful, dif_pos hlaw, minmaxBody_eq]; rfl)

public theorem step_fminnm_form : Forms.ScalarFP.MinMax.Fminnm.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.MinMax.Fminnm.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _ Forms.ScalarFP.MinMax.Fminnm.data rfl x
  have h_ftype : fld (Forms.ScalarFP.MinMax.Fminnm.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fminnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.MinMax.Fminnm.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fminnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.MinMax.Fminnm.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fminnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.MinMax.Fminnm.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb', Forms.ScalarFP.MinMax.Fminnm.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fminnm real _ pc (Forms.ScalarFP.MinMax.Fminnm.encode x) x.ftype x.rm x.rn
      x.rd s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB, Forms.ScalarFP.MinMax.Fminnm.body,
      Forms.ScalarFP.MinMax.Fminnm.tail, Forms.ScalarFP.MinMax.Fminnm.dst,
      Forms.ScalarFP.MinMax.Fminnm.src, Forms.ScalarFP.MinMax.Fminnm.other,
      Case.ofLawful, dif_pos hlaw, minmaxBody_eq]; rfl)

public theorem step_fmsub_form : Forms.ScalarFP.NegatedArithmetic.Fmsub.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.NegatedArithmetic.Fmsub.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.NegatedArithmetic.Fmsub.data rfl x
  have h_ftype : fld (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ra : fld (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) 10 5 = x.ra := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fmsub real _ pc (Forms.ScalarFP.NegatedArithmetic.Fmsub.encode x) x.ftype
      x.rm x.ra x.rn x.rd s ready hb hmask h_ftype h_rm h_ra h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.NegatedArithmetic.Fmsub.body,
      Forms.ScalarFP.NegatedArithmetic.Fmsub.tail,
      Forms.ScalarFP.NegatedArithmetic.Fmsub.accepted,
      Case.ofLawful, dif_pos hlaw]
    rw [selectProgram_eq _ _ _ _ (fun fmt => fusedProg_eq real fmt _ _ _ _ _ _)]; rfl)

public theorem step_fnmadd_form : Forms.ScalarFP.NegatedArithmetic.Fnmadd.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.NegatedArithmetic.Fnmadd.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.NegatedArithmetic.Fnmadd.data rfl x
  have h_ftype : fld (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ra : fld (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) 10 5 = x.ra := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fnmadd real _ pc (Forms.ScalarFP.NegatedArithmetic.Fnmadd.encode x) x.ftype
      x.rm x.ra x.rn x.rd s ready hb hmask h_ftype h_rm h_ra h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.body,
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.tail,
      Forms.ScalarFP.NegatedArithmetic.Fnmadd.accepted,
      Case.ofLawful, dif_pos hlaw]
    rw [selectProgram_eq _ _ _ _ (fun fmt => fusedProg_eq real fmt _ _ _ _ _ _)]; rfl)

public theorem step_fnmsub_form : Forms.ScalarFP.NegatedArithmetic.Fnmsub.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.NegatedArithmetic.Fnmsub.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.NegatedArithmetic.Fnmsub.data rfl x
  have h_ftype : fld (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_ra : fld (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) 10 5 = x.ra := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fnmsub real _ pc (Forms.ScalarFP.NegatedArithmetic.Fnmsub.encode x) x.ftype
      x.rm x.ra x.rn x.rd s ready hb hmask h_ftype h_rm h_ra h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.body,
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.tail,
      Forms.ScalarFP.NegatedArithmetic.Fnmsub.accepted,
      Case.ofLawful, dif_pos hlaw]
    rw [selectProgram_eq _ _ _ _ (fun fmt => fusedProg_eq real fmt _ _ _ _ _ _)]; rfl)

public theorem step_fnmul_form : Forms.ScalarFP.NegatedArithmetic.Fnmul.data.Step := by
  dsimp only [FormData.Step, Forms.ScalarFP.NegatedArithmetic.Fnmul.data]
  intro c hc real _ hlaw x pc s ready hctx
  have hmask := IsaWitness.Forms.Export.encode_mask _
    Forms.ScalarFP.NegatedArithmetic.Fnmul.data rfl x
  have h_ftype : fld (Forms.ScalarFP.NegatedArithmetic.Fnmul.encode x) 22 2 = x.ftype := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rm : fld (Forms.ScalarFP.NegatedArithmetic.Fnmul.encode x) 16 5 = x.rm := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rn : fld (Forms.ScalarFP.NegatedArithmetic.Fnmul.encode x) 5 5 = x.rn := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  have h_rd : fld (Forms.ScalarFP.NegatedArithmetic.Fnmul.encode x) 0 5 = x.rd := by
    simp (discharger := decide) only [fld_eq_extractLsb',
      Forms.ScalarFP.NegatedArithmetic.Fnmul.encode,
      extract_append_lo, extract_append_hi, extract_self, Nat.reduceSub]
  rcases realEod_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    have h := step_fnmul real _ pc (Forms.ScalarFP.NegatedArithmetic.Fnmul.encode x) x.ftype
      x.rm x.rn x.rd s ready hb hmask h_ftype h_rm h_rn h_rd
    rw [h]
    simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB,
      Forms.ScalarFP.NegatedArithmetic.Fnmul.body,
      Forms.ScalarFP.NegatedArithmetic.Fnmul.tail,
      Forms.ScalarFP.NegatedArithmetic.Fnmul.accepted,
      Case.ofLawful, dif_pos hlaw]
    rw [selectProgram_eq _ _ _ _ (fun fmt => nmulProg_eq real fmt _ _ _)]; rfl)

end IsaWitness.Release.FormsStep.ScalarFpMinMaxNeg
