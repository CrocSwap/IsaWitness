/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeRound
public import IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
public import IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
public import IsaWitness.Release.FormsStep.VectorKit

/-! # `Release.FormsStep.ScalarFpRoundIntBridge`:
    `EffectsEq` + `Prog` bridges for all 29 ScalarFP RoundInt forms (D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge
open Sail Sail.SailReal ArmFull IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeRound
open IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.VectorKit

public def toFpRounding :
    Forms.ScalarFP.ToFixed.Rounding → FpRoundIntegralValue.FpRounding
  | .tiesEven => .tiesEven
  | .towardPositive => .towardPositive
  | .towardNegative => .towardNegative
  | .towardZero => .towardZero
  | .tiesAway => .tiesAway

public def toRIWidth :
    Forms.ScalarFP.RoundIntegralN.Width → FpRoundIntegralValue.RI_N.Width
  | .word => .word
  | .doubleword => .doubleword

public def toSimdRILayout : {fmt : Forms.ScalarFP.Format} → {w : Nat} →
    Forms.ScalarFP.SimdRoundIntegral.Layout fmt w →
    SimdFpRoundIntHalf.SLayout (toFormat fmt) w
  | .half, _, .halves wide => .halves wide
  | .single, _, .singles wide => .singles wide
  | .double, _, .doubles => .doubles

public def toSimdRINLayout : {width : Forms.ScalarFP.RoundIntegralN.Width} → {w : Nat} →
    Forms.ScalarFP.SimdRoundIntegralN.Layout width w →
    SimdFpRoundIntN.Layout (toRIWidth width) w
  | .word, _, .singles wide => .singles wide
  | .doubleword, _, .doubles => .doubles

public theorem bumps_eq (sites : List Nat) {p₁ p₂ : Prog} (h : p₁ = p₂) :
    Forms.Impl.BtiStep.bumps sites p₁ = Std.BtiStep.bumps sites p₂ := by
  subst h; rfl

public theorem fpcrMode_eq (fpcr : BitVec 64) :
    toFpRounding (Forms.ScalarFP.RoundIntegralN.fpcrMode fpcr) =
      FpRoundIntegralValue.RI_N.fpcrMode fpcr := by
  unfold Forms.ScalarFP.RoundIntegralN.fpcrMode FpRoundIntegralValue.RI_N.fpcrMode
  cases (ArmFull.Functions._get_FPCRType_RMode fpcr).toNat with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ _ => rfl

private theorem increment_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (mode : Forms.ScalarFP.ToFixed.Rounding) (error : real) (floor : Int) :
    Forms.ScalarFP.RoundIntegralN.increment mode error floor =
      FpRoundIntegralValue.RI_N.increment (toFpRounding mode) error floor := by
  cases mode <;> rfl

private theorem outOfRange_eq (size : Forms.ScalarFP.RoundIntegralN.Width) (n : Int) :
    Forms.ScalarFP.RoundIntegralN.outOfRange size n =
      FpRoundIntegralValue.RI_N.outOfRange (toRIWidth size) n := by
  cases size <;> rfl

private theorem rin_invalid_eq (width size : Forms.ScalarFP.RoundIntegralN.Width)
    (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegralN.invalid width size fpcr).lower k =
      (FpRoundIntegralValue.RI_N.invalid (toRIWidth width) (toRIWidth size) fpcr).lower
        (fun v => k (by cases width <;> exact v)) := by
  cases width <;> cases size <;> intro k <;>
    exact effectsEq_seqRight (effectsEq_signal .FPExc_InvalidOp fpcr) (effectsEq_pure _) k

private theorem rin_zeroOrRound_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (width size : Forms.ScalarFP.RoundIntegralN.Width) (sgn : BitVec 1) (n : Int)
    (ok₁ : Forms.ScalarFP.RoundIntegralN.outOfRange size n = false)
    (ok₂ : FpRoundIntegralValue.RI_N.outOfRange (toRIWidth size) n = false) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegralN.zeroOrRound
      (real := real) width size sgn n ok₁ fpcr).lower k =
      (FpRoundIntegralValue.RI_N.zeroOrRound (real := real) (toRIWidth width) (toRIWidth size)
        sgn n ok₂ fpcr).lower (fun v => k (by cases width <;> exact v)) := by
  cases width <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegralN.zeroOrRound FpRoundIntegralValue.RI_N.zeroOrRound
    dsimp only
    by_cases hz : eq_real (to_real n : real) 0 = true
    · simp only [hz, ↓reduceDIte]; exact effectsEq_pure _ k
    · simp only [hz]; exact round_eq _ _ _ _ _ _ _ k)

private theorem rin_finite_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (width size : Forms.ScalarFP.RoundIntegralN.Width)
    (mode : Forms.ScalarFP.ToFixed.Rounding) (sgn : BitVec 1) (value : real) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegralN.finite width size mode sgn value fpcr).lower k =
      (FpRoundIntegralValue.RI_N.finite (toRIWidth width) (toRIWidth size)
        (toFpRounding mode) sgn value fpcr).lower (fun v => k (by cases width <;> exact v)) := by
  cases width <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegralN.finite FpRoundIntegralValue.RI_N.finite
    dsimp only
    rw [increment_eq]
    generalize (if FpRoundIntegralValue.RI_N.increment (toFpRounding mode)
        (sub_real value (to_real (round_down value)))
        (round_down value) = true then
        round_down value + 1
      else round_down value) = rounded
    by_cases hok : FpRoundIntegralValue.RI_N.outOfRange (toRIWidth size) rounded = false
    · have hok₁ : Forms.ScalarFP.RoundIntegralN.outOfRange size rounded = false := by
        rw [outOfRange_eq]; exact hok
      simp only [hok₁, hok, ↓reduceDIte]
      refine effectsEq_bind (rin_zeroOrRound_eq _ size sgn rounded hok₁ hok fpcr) (fun res => ?_) k
      by_cases hex : (bne (sub_real value (to_real (round_down value))) 0) = true
      · simp only [hex, ↓reduceIte]
        exact effectsEq_seqRight (effectsEq_signal .FPExc_Inexact fpcr) (effectsEq_pure res)
      · simp only [hex, Bool.false_eq_true, ↓reduceIte]
        exact effectsEq_seqRight (effectsEq_pure ()) (effectsEq_pure res)
    · have hok₁ : ¬ Forms.ScalarFP.RoundIntegralN.outOfRange size rounded = false := by
        rw [outOfRange_eq]; exact hok
      simp only [hok₁, hok]
      exact rin_invalid_eq _ size fpcr k)

private theorem rin_complete_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (width size : Forms.ScalarFP.RoundIntegralN.Width)
    (mode : Forms.ScalarFP.ToFixed.Rounding) (fpcr : BitVec 64)
    (input : ArmFull.FPType × BitVec 1 × real) :
    ∀ k, (Forms.ScalarFP.RoundIntegralN.complete width size mode fpcr input).lower k =
      (FpRoundIntegralValue.RI_N.complete (toRIWidth width) (toRIWidth size)
        (toFpRounding mode) fpcr input).lower (fun v => k (by cases width <;> exact v)) := by
  cases width <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegralN.complete FpRoundIntegralValue.RI_N.complete
    exact effectsEq_ite (fun _ => rin_invalid_eq _ size fpcr)
      (fun _ => effectsEq_ite (fun _ => effectsEq_pure _)
        (fun _ => rin_finite_eq _ size mode input.2.1 input.2.2 fpcr)) k)

public theorem rin_compute_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (width size : Forms.ScalarFP.RoundIntegralN.Width)
    (mode : Forms.ScalarFP.ToFixed.Rounding)
    (op : BitVec width.format.bits) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegralN.compute width size mode op fpcr).lower k =
      (FpRoundIntegralValue.RI_N.compute (toRIWidth width) (toRIWidth size)
        (toFpRounding mode) (by cases width <;> exact op) fpcr).lower
        (fun v => k (by cases width <;> exact v)) := by
  cases width <;> (
    unfold Forms.ScalarFP.RoundIntegralN.compute FpRoundIntegralValue.RI_N.compute
      Forms.ScalarFP.RoundIntegralN.entrySites FpRoundIntegralValue.RI_N.entrySites
    dsimp only [List.foldr]
    iterate 10 (apply effectsEq_bump)
    exact effectsEq_bind effectsEq_alternate (fun alt =>
      effectsEq_bind (unpackWithExceptions_eq _ op fpcr _) (fun inp =>
        rin_complete_eq _ size mode fpcr inp)))

private theorem ri_repack_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (sgn : BitVec 1) (n : Int)
    (fits : n.natAbs < (2 : Nat)^8192) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegral.repack (real := real) fmt sgn n fits fpcr).lower k =
      (FpRoundIntegralValue.RI.repack (real := real) (toFormat fmt) sgn n fits fpcr).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegral.repack FpRoundIntegralValue.RI.repack
    dsimp only
    by_cases hz : eq_real (to_real n : real) 0 = true
    · simp only [hz, ↓reduceDIte]; exact effectsEq_pure _ k
    · simp only [hz]; exact round_eq _ _ _ _ _ _ _ k)

private theorem ri_finiteResult_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (exactInexact : Bool) (fpcr : BitVec 64) (sgn : BitVec 1) (value : real)
    (fits₁ : Nonempty (Forms.ScalarFP.BoundedRatio 1280 value))
    (fits₂ : Nonempty (FpBounds.BoundedRatio 1280 value)) :
    ∀ k,
      (Forms.ScalarFP.RoundIntegral.finiteResult fmt mode exactInexact fpcr sgn value fits₁).lower
      k =
      (FpRoundIntegralValue.RI.finiteResult (toFormat fmt) (toFpRounding mode)
        exactInexact fpcr sgn value fits₂).lower (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> cases mode <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegral.finiteResult FpRoundIntegralValue.RI.finiteResult
    refine effectsEq_bump 1104 (effectsEq_bind (ri_repack_eq _ sgn _ _ fpcr) (fun res => ?_)) k
    by_cases hex : (bne (sub_real value (to_real (round_down value))) 0 && exactInexact) = true
    · simp only [hex, ↓reduceIte]
      exact effectsEq_seqRight (effectsEq_signal .FPExc_Inexact fpcr) (effectsEq_pure res)
    · simp only [hex, Bool.false_eq_true, ↓reduceIte]
      exact effectsEq_seqRight (effectsEq_pure ()) (effectsEq_pure res))

private theorem ri_complete_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (exactInexact : Bool) (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (p : ArmFull.FPType × BitVec 1 × real)
    (hp₁ : Forms.ScalarFP.checkedOperand (p.1, p.2.2))
    (hp₂ : FpUnpackBounds.checkedOperand (p.1, p.2.2)) :
    ∀ k, (Forms.ScalarFP.RoundIntegral.complete fmt mode exactInexact op fpcr ⟨p, hp₁⟩).lower k =
      (FpRoundIntegralValue.RI.complete (toFormat fmt) (toFpRounding mode) exactInexact
        (by cases fmt <;> exact op) fpcr ⟨p, hp₂⟩).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegral.complete FpRoundIntegralValue.RI.complete
    refine effectsEq_bump 1103 ?_ k
    dsimp only
    by_cases hn : FpRoundIntegralValue.RI.nan p.1 = true
    · have hn₁ : Forms.ScalarFP.RoundIntegral.nan p.1 = true := hn
      simp only [hn₁, hn, ↓reduceDIte]
      exact processNaN_eq _ op fpcr true p.1 _
    · have hn₁ : ¬ Forms.ScalarFP.RoundIntegral.nan p.1 = true := hn
      simp only [hn₁, hn]
      by_cases hi : (p.1 == ArmFull.FPType.FPType_Infinity) = true
      · simp only [hi, ↓reduceDIte]; exact effectsEq_pure _
      · simp only [hi]
        exact effectsEq_ite (fun _ => effectsEq_pure _)
          (fun _ => ri_finiteResult_eq _ mode exactInexact fpcr p.2.1 p.2.2 _ _))

private theorem checkedOperand_iff {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (a : ArmFull.FPType × BitVec 1 × real) :
    Forms.ScalarFP.checkedOperand (a.1, a.2.2) ↔
    FpUnpackBounds.checkedOperand (a.1, a.2.2) := by
  unfold Forms.ScalarFP.checkedOperand Forms.ScalarFP.withinFinite
    FpUnpackBounds.checkedOperand FpUnpackBounds.withinFinite
  constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨fun hf => (h1 hf).elim fun b => ⟨?_⟩, h2⟩ <;>
    exact ⟨b.numerator, b.denominator, b.positive, b.numerator_fits, b.denominator_fits,
      b.represents⟩

public theorem ri_compute_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (exactInexact : Bool) (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.RoundIntegral.compute fmt mode exactInexact op fpcr).lower k =
      (FpRoundIntegralValue.RI.compute (toFormat fmt) (toFpRounding mode) exactInexact
        (by cases fmt <;> exact op) fpcr).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> (
    intro k
    unfold Forms.ScalarFP.RoundIntegral.compute FpRoundIntegralValue.RI.compute
    exact effectsEq_bump 1097 (effectsEq_bump 1098 (effectsEq_bump 1099
      (effectsEq_bump 1100 (effectsEq_bump 1101 (effectsEq_bump 1102
        (effectsEq_bind effectsEq_alternate (fun alt => by
          unfold Forms.ScalarFP.RoundIntegral.computeTail FpRoundIntegralValue.RI.computeTail
          exact effectsEq_refine_bind (unpackWithExceptions_eq _ op fpcr _) checkedOperand_iff
            (fun p hp₁ hp₂ => ri_complete_eq _ mode exactInexact op fpcr p hp₁ hp₂)))))))) k)

private theorem scalarRI_accept_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fmt : Forms.ScalarFP.Format)
    (fixed : Forms.ScalarFP.ToFixed.Rounding) (precise : Bool) (d n : Fin 32) :
    Forms.ScalarFP.ScalarRoundIntegral.accept real site bti current fmt fixed precise d n =
      ScalarFpRoundInt.riAccept real site bti current (toFormat fmt) (toFpRounding fixed)
        precise d n := by
  have hprog (m : Forms.ScalarFP.ToFixed.Rounding) :
      Forms.ScalarFP.ScalarRoundIntegral.program (real := real) fmt precise m d n =
      ScalarFpRoundInt.riProg real (toFormat fmt) precise (toFpRounding m) d n := by
    unfold Forms.ScalarFP.ScalarRoundIntegral.program ScalarFpRoundInt.riProg
    cases fmt
    · exact calculation_eq .half d d _ _ rfl _ _
        (fun op fpcr => ri_compute_eq .half m precise op fpcr)
    · exact calculation_eq .single d d _ _ rfl _ _
        (fun op fpcr => ri_compute_eq .single m precise op fpcr)
    · exact calculation_eq .double d d _ _ rfl _ _
        (fun op fpcr => ri_compute_eq .double m precise op fpcr)
  unfold Forms.ScalarFP.ScalarRoundIntegral.accept ScalarFpRoundInt.riAccept
  apply congrArg (Prog.bump site)
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, Forms.Impl.EodCases.eodW,
    Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, hprog, toFpRounding]
  · simp only [↓reduceIte]
    apply congrArg (Prog.peek _)
    funext fpcr
    simp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, ← fpcrMode_eq, hprog]

public theorem scalarRI_prog_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (bti current : Bool) (fixed : Forms.ScalarFP.ToFixed.Rounding)
    (precise : Bool) (ftype : BitVec 2) (d n : Fin 32) :
    Forms.ScalarFP.ScalarRoundIntegral.scalarProg real site bti current fixed precise ftype d n =
      ScalarFpRoundInt.riBody real site bti current (toFpRounding fixed) precise ftype d n := by
  unfold Forms.ScalarFP.ScalarRoundIntegral.scalarProg ScalarFpRoundInt.riBody
    Forms.ScalarFP.ScalarRoundIntegral.reject FpKit.eodInvalid
  rcases ScalarFpKit.bit2_cases ftype with rfl | rfl | rfl | rfl <;>
    simp only [Forms.ScalarFP.Format.select, FpKit.Format.select,
      Forms.Impl.SimdAccess.testRegs, Std.SimdAccess.testRegs,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, scalarRI_accept_eq] <;> rfl

private theorem scalarRIN_accept_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti current : Bool) (w size : Forms.ScalarFP.RoundIntegralN.Width) (d n : Fin 32) :
    Forms.ScalarFP.ScalarRoundIntegralN.accept real bti current w size d n =
      ScalarFpRoundInt.rinAccept real bti current (toRIWidth w) (toRIWidth size) d n := by
  have hprog (m : Forms.ScalarFP.ToFixed.Rounding) :
      Forms.ScalarFP.ScalarRoundIntegralN.program (real := real) w size m d n =
      ScalarFpRoundInt.rinProg real (toRIWidth w) (toRIWidth size) (toFpRounding m) d n := by
    unfold Forms.ScalarFP.ScalarRoundIntegralN.program ScalarFpRoundInt.rinProg
    cases w
    · exact calculation_eq .single d d _ _ rfl _ _
        (fun op fpcr => rin_compute_eq .word size m op fpcr)
    · exact calculation_eq .double d d _ _ rfl _ _
        (fun op fpcr => rin_compute_eq .doubleword size m op fpcr)
  unfold Forms.ScalarFP.ScalarRoundIntegralN.accept ScalarFpRoundInt.rinAccept
  cases current
  · simp only [Bool.false_eq_true, ↓reduceIte, Forms.Impl.EodCases.eodW,
    Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, hprog, toFpRounding]
  · simp only [↓reduceIte]
    apply congrArg (Prog.peek _)
    funext fpcr
    simp only [Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, ← fpcrMode_eq, hprog]

public theorem scalarRIN_prog_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti current : Bool) (size : Forms.ScalarFP.RoundIntegralN.Width)
    (ftype : BitVec 1) (d n : Fin 32) :
    Forms.ScalarFP.ScalarRoundIntegralN.scalarProg real bti current size ftype d n =
      ScalarFpRoundInt.rinBody real bti current (toRIWidth size) ftype d n := by
  unfold Forms.ScalarFP.ScalarRoundIntegralN.scalarProg ScalarFpRoundInt.rinBody
    Forms.ScalarFP.ScalarRoundIntegralN.reject FpKit.eodInvalid
  rcases ScalarFpKit.bit1_cases ftype with rfl | rfl <;>
    simp only [Forms.ScalarFP.ScalarRoundIntegralN.fpWidth, ScalarFpRoundInt.fpWidth,
      Forms.Impl.SimdAccess.testRegs, Std.SimdAccess.testRegs,
      Forms.Impl.EodCases.eodW, Forms.Impl.EodCases.bteCall,
      Std.EodCases.eodW, Std.EodCases.bteCall, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        toRIWidth, scalarRIN_accept_eq]

end IsaWitness.Release.FormsStep.ScalarFpRoundIntBridge
