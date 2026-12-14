/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
public import IsaWitness.Release.FormsStep.VectorKit

/-! # `Release.FormsStep.ScalarFpConvToFixedBridge`:
    `EffectsEq` + `Prog` bridges for all 56 ToFixed ScalarFP forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.VectorKit

public def toToFixedRounding :
    Forms.ScalarFP.ToFixed.Rounding → FpFixedPointValue.Rounding
  | .tiesEven => .tiesEven
  | .towardPositive => .towardPositive
  | .towardNegative => .towardNegative
  | .towardZero => .towardZero
  | .tiesAway => .tiesAway

public def toIntSize :
    Forms.ScalarFP.Convert.IntSize → FpToIntValue.IntSize
  | .word => .word
  | .doubleword => .doubleword

public def toToFixedGeom : {fmt : Forms.ScalarFP.Format} → {w : Nat} →
    Forms.ScalarFP.SimdToFixed.Geometry fmt w →
    FpSimdToFixedValue.Geometry (toFormat fmt) w
  | .half, _, .scalar .half => .scalar .half
  | .single, _, .scalar .single => .scalar .single
  | .double, _, .scalar .double => .scalar .double
  | .half, _, .vectorHalf wide => .vectorHalf wide
  | .single, _, .vectorSingle wide => .vectorSingle wide
  | .double, _, .vectorDouble => .vectorDouble

public theorem checkFpen_eq {p₁ p₂ : Prog} (h : p₁ = p₂) :
    Forms.Impl.SimdAccess.checkFpen p₁ = Std.SimdAccess.checkFpen p₂ := by
  subst h; rfl

public theorem checkAdvSimd_eq {p₁ p₂ : Prog} (h : p₁ = p₂) :
    Forms.Impl.SimdAccess.checkAdvSimd p₁ = Std.SimdAccess.checkAdvSimd p₂ := by
  subst h; rfl

public theorem bumps_eq (sites : List Nat) {p₁ p₂ : Prog} (h : p₁ = p₂) :
    Forms.Impl.BtiStep.bumps sites p₁ = Std.BtiStep.bumps sites p₂ := by
  subst h; rfl

private theorem resultBumps_eq {α : Type} (sites : List Nat)
    (m₁ : Forms.ScalarFP.Effects α) (m₂ : FpEffects.Effects α) (h : EffectsEq m₁ m₂) :
    EffectsEq (Forms.ScalarFP.ToFixed.resultBumps sites m₁)
      (FpFixedPointValue.resultBumps sites m₂) := by
  induction sites with
  | nil => exact h
  | cons a t ih =>
    intro k
    unfold Forms.ScalarFP.ToFixed.resultBumps FpFixedPointValue.resultBumps
    exact effectsEq_bump a ih k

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

private theorem roundUp_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (mode : Forms.ScalarFP.ToFixed.Rounding) (error : real) (floor : Int) :
    Forms.ScalarFP.ToFixed.roundUp mode error floor =
    FpFixedPointValue.roundUp (toToFixedRounding mode) error floor := by
  cases mode <;> rfl

private theorem scale_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fraction : Nat) (v : real) :
    Forms.ScalarFP.ToFixed.scale fraction v = FpFixedPointValue.scale fraction v := by
  cases fraction <;> rfl

private theorem finishing_eq_h (outcome : BitVec 16 × Bool) (inexact : Bool) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.ToFixed.finishing .half outcome inexact fpcr)
      (FpFixedPointValue.finishing .half outcome inexact fpcr) := by
  unfold Forms.ScalarFP.ToFixed.finishing FpFixedPointValue.finishing; solve_effects

private theorem finishing_eq_s (outcome : BitVec 32 × Bool) (inexact : Bool) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.ToFixed.finishing .single outcome inexact fpcr)
      (FpFixedPointValue.finishing .single outcome inexact fpcr) := by
  unfold Forms.ScalarFP.ToFixed.finishing FpFixedPointValue.finishing; solve_effects

private theorem finishing_eq_d (outcome : BitVec 64 × Bool) (inexact : Bool) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.ToFixed.finishing .double outcome inexact fpcr)
      (FpFixedPointValue.finishing .double outcome inexact fpcr) := by
  unfold Forms.ScalarFP.ToFixed.finishing FpFixedPointValue.finishing; solve_effects

private theorem fromUnpacked_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (size : Forms.ScalarFP.Format) (fraction : Nat) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (unsigned : Bool) (input : ArmFull.FPType × BitVec 1 × real) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.ToFixed.fromUnpacked size fraction mode unsigned input fpcr).lower k =
      (FpFixedPointValue.fromUnpacked (toFormat size) fraction (toToFixedRounding mode)
        unsigned input fpcr).lower (fun v => k (by cases size <;> exact v)) := by
  cases size
  · unfold Forms.ScalarFP.ToFixed.fromUnpacked FpFixedPointValue.fromUnpacked
    dsimp only [toFormat]; rw [scale_eq, roundUp_eq]; intro k
    refine effectsEq_ite (c := Forms.ScalarFP.ToFixed.nan input.1 = true) ?_ ?_ k
    · intro _; exact effectsEq_bind (effectsEq_signal _ _)
        (fun _ => effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_h _ _ _)))
    · intro _; exact effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_h _ _ _))
  · unfold Forms.ScalarFP.ToFixed.fromUnpacked FpFixedPointValue.fromUnpacked
    dsimp only [toFormat]; rw [scale_eq, roundUp_eq]; intro k
    refine effectsEq_ite (c := Forms.ScalarFP.ToFixed.nan input.1 = true) ?_ ?_ k
    · intro _; exact effectsEq_bind (effectsEq_signal _ _)
        (fun _ => effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_s _ _ _)))
    · intro _; exact effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_s _ _ _))
  · unfold Forms.ScalarFP.ToFixed.fromUnpacked FpFixedPointValue.fromUnpacked
    dsimp only [toFormat]; rw [scale_eq, roundUp_eq]; intro k
    refine effectsEq_ite (c := Forms.ScalarFP.ToFixed.nan input.1 = true) ?_ ?_ k
    · intro _; exact effectsEq_bind (effectsEq_signal _ _)
        (fun _ => effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_d _ _ _)))
    · intro _; exact effectsEq_bump _ (resultBumps_eq _ _ _ (finishing_eq_d _ _ _))

public theorem floatToIntegerScaled_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt size : Forms.ScalarFP.Format) (fraction : Nat) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (unsigned : Bool) (op : BitVec fmt.bits) (fpcr : BitVec 64) :
    ∀ k, (Forms.ScalarFP.ToFixed.floatToIntegerScaled (real := real) fmt size fraction mode
        unsigned op fpcr).lower k =
      (FpFixedPointValue.floatToIntegerScaled (real := real) (toFormat fmt) (toFormat size)
        fraction (toToFixedRounding mode) unsigned (by cases fmt <;> exact op) fpcr).lower
        (fun v => k (by cases size <;> exact v)) := by
  cases fmt <;> cases size <;> (
    unfold Forms.ScalarFP.ToFixed.floatToIntegerScaled FpFixedPointValue.floatToIntegerScaled
    dsimp only [toFormat]
    refine resultBumps_eq _ _ _ (effectsEq_bind effectsEq_alternate (fun alt => ?_))
    refine effectsEq_bind (unpackWithExceptions_eq _ _ _ _) (fun inp => ?_)
    exact fromUnpacked_eq _ _ _ _ inp fpcr)

private theorem writeback_eq_w (d : BitVec 5) :
    Forms.ScalarFP.ToInt.writeback .word d = FpToIntValue.writeback .word d := by
  funext v
  unfold Forms.ScalarFP.ToInt.writeback FpToIntValue.writeback
  have h : (fun _ : IsaWitness.ModelIface.Model.Regs =>
      IsaWitness.ModelIface.Model.BitVec.zeroExtend v 64) =
      (fun _ => Sail.BitVec.zeroExtend v 64) := rfl
  rw [h]; rfl

private theorem writeback_eq_d (d : BitVec 5) :
    Forms.ScalarFP.ToInt.writeback .doubleword d = FpToIntValue.writeback .doubleword d := by
  funext v
  unfold Forms.ScalarFP.ToInt.writeback FpToIntValue.writeback
  have h : (fun _ : IsaWitness.ModelIface.Model.Regs =>
      IsaWitness.ModelIface.Model.BitVec.zeroExtend v 64) =
      (fun _ => Sail.BitVec.zeroExtend v 64) := rfl
  rw [h]; rfl

public theorem toInt_programCore_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize)
    (d : BitVec 5) (n : Fin 32) (unsigned : Bool) (mode : Forms.ScalarFP.ToFixed.Rounding)
    (first last fraction : Nat) :
    Forms.ScalarFP.ToInt.programCore (real := real) fmt size d n unsigned mode first last fraction =
    FpToIntValue.programCore (real := real) (toFormat fmt) (toIntSize size) d n unsigned
      (toToFixedRounding mode) first last fraction := by
  cases fmt <;> cases size <;> (
    unfold Forms.ScalarFP.ToInt.programCore FpToIntValue.programCore
      Forms.ScalarFP.ToInt.transfer FpToIntValue.transfer
      Forms.ScalarFP.ToInt.convertAt FpToIntValue.convertAt
    dsimp only [toFormat, toIntSize]
    refine checkFpen_eq (congrArg (Prog.peek _) (funext fun fpcr => ?_))
    refine askMerging_eq (fun _ => fpcr) (fun _ => ?_)
    refine bumps_eq _ (congrArg (Prog.peek _) (funext fun op => ?_))
    first | rw [writeback_eq_w] | rw [writeback_eq_d]
    exact floatToIntegerScaled_eq _ _ _ _ _ _ _ _)

private theorem simdStepProg_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fmt : Forms.ScalarFP.Format) {w : Nat} (fraction : Nat)
    (mode : Forms.ScalarFP.ToFixed.Rounding) (unsigned : Bool) (fpcr : BitVec 64)
    (operand : BitVec w) (i : Nat) (acc : BitVec 128) (k : BitVec 128 → Prog) :
    Forms.ScalarFP.SimdToFixed.stepProg (real := real) fmt fraction mode unsigned fpcr operand i
      acc k =
    FpSimdToFixedValue.stepProg (real := real) (toFormat fmt) fraction (toToFixedRounding mode)
      unsigned fpcr operand i acc k := by
  cases fmt
  · unfold Forms.ScalarFP.SimdToFixed.stepProg FpSimdToFixedValue.stepProg
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 16 => k (Forms.Impl.VectorLanes.insert acc i 16 v)) =
        (fun v : BitVec 16 => k (Std.VectorLanes.insert acc i 16 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact floatToIntegerScaled_eq (real := real) .half .half fraction mode unsigned _ fpcr _
  · unfold Forms.ScalarFP.SimdToFixed.stepProg FpSimdToFixedValue.stepProg
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 32 => k (Forms.Impl.VectorLanes.insert acc i 32 v)) =
        (fun v : BitVec 32 => k (Std.VectorLanes.insert acc i 32 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact floatToIntegerScaled_eq (real := real) .single .single fraction mode unsigned _ fpcr _
  · unfold Forms.ScalarFP.SimdToFixed.stepProg FpSimdToFixedValue.stepProg
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 64 => k (Forms.Impl.VectorLanes.insert acc i 64 v)) =
        (fun v : BitVec 64 => k (Std.VectorLanes.insert acc i 64 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact floatToIntegerScaled_eq (real := real) .double .double fraction mode unsigned _ fpcr _

private theorem writeV_eq (d : Fin 32) (v : BitVec 128) :
    Forms.Impl.SimdReg.writeV d (fun _ => v) = Std.SimdReg.writeV d (fun _ => v) := rfl

private theorem rangeTransfer_from_congr {α : Type}
    {s₁ s₂ : Nat → α → (α → Prog) → Prog} (hs : ∀ i a k, s₁ i a k = s₂ i a k)
    {done₁ done₂ : α → Prog} (hd : ∀ a, done₁ a = done₂ a) : ∀ count i acc,
    Forms.Impl.RangeTransfer.programFrom i count s₁ acc done₁ =
    Std.RangeTransfer.programFrom i count s₂ acc done₂
  | 0, _, acc => hd acc
  | count + 1, i, acc => by
    unfold Forms.Impl.RangeTransfer.programFrom Std.RangeTransfer.programFrom
    rw [hs]; apply congrArg (s₂ i acc); funext acc'
    exact rangeTransfer_from_congr hs hd count (i + 1) acc'

public theorem rangeTransfer_congr {α : Type} (n : Nat)
    {s₁ s₂ : Nat → α → (α → Prog) → Prog} (hs : ∀ i a k, s₁ i a k = s₂ i a k)
    (init : α) {done₁ done₂ : α → Prog} (hd : ∀ a, done₁ a = done₂ a) :
    Forms.Impl.RangeTransfer.program n s₁ init done₁ =
    Std.RangeTransfer.program n s₂ init done₂ :=
  rangeTransfer_from_congr hs hd n 0 init

private theorem lanes_eq {fmt : Forms.ScalarFP.Format} {w : Nat}
    (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) :
    g.lanes = (toToFixedGeom g).lanes := by
  cases g with
  | scalar => cases fmt <;> rfl
  | vectorHalf wide => cases wide <;> rfl
  | vectorSingle wide => cases wide <;> rfl
  | vectorDouble => rfl

public theorem simdToFixed_programAt_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (site : Nat) (fmt : Forms.ScalarFP.Format) {w : Nat}
    (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) (fraction : Nat)
    (mode : Forms.ScalarFP.ToFixed.Rounding) (unsigned : Bool) (d n : Fin 32) :
    Forms.ScalarFP.SimdToFixed.programAt (real := real) site fmt g fraction mode unsigned d n =
    FpSimdToFixedValue.programAt (real := real) site (toFormat fmt) (toToFixedGeom g) fraction
      (toToFixedRounding mode) unsigned d n := by
  unfold Forms.ScalarFP.SimdToFixed.programAt FpSimdToFixedValue.programAt
    Forms.ScalarFP.SimdToFixed.mergeProg FpSimdToFixedValue.mergeProg
    Forms.ScalarFP.SimdToFixed.resultProg FpSimdToFixedValue.resultProg
    Forms.ScalarFP.SimdToFixed.laneProgram FpSimdToFixedValue.laneProgram
  apply checkAdvSimd_eq
  have hread : Forms.Impl.SimdReg.readV n w = Std.SimdReg.readV n w := rfl
  have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
  have hlanes := lanes_eq g
  rw [hread]
  apply congrArg (Prog.peek _); funext operand
  apply congrArg (Prog.bump _)
  rw [hfpcr]
  apply congrArg (Prog.peek _); funext fpcr
  rw [hlanes]
  split
  · refine askMerging_eq (fun _ => fpcr) (fun merge => ?_)
    cases merge
    · exact rangeTransfer_congr _ (fun i a next => simdStepProg_eq fmt _ _ _ _ _ _ _ _) _
        (fun final => writeV_eq d final)
    · have hreadD : Forms.Impl.SimdReg.readV d 128 = Std.SimdReg.readV d 128 := rfl
      rw [hreadD]
      apply congrArg (Prog.peek _); funext init
      exact rangeTransfer_congr _ (fun i a next => simdStepProg_eq fmt _ _ _ _ _ _ _ _) _
        (fun final => writeV_eq d final)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact rangeTransfer_congr _ (fun i a next => simdStepProg_eq fmt _ _ _ _ _ _ _ _) _
      (fun final => writeV_eq d final)


public theorem toIntScaled_byWidth_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] (bti : Bool)
    (fmt : Forms.ScalarFP.Format) (unsigned : Bool) (d : BitVec 5) (n : Fin 32)
    (sf : BitVec 1) (scale : BitVec 6) :
    Forms.ScalarFP.ToIntScaled.byWidth real bti fmt unsigned d n sf scale =
    ScalarFpToFixed.scaledByWidth real bti (toFormat fmt) unsigned d n sf scale := by
  unfold Forms.ScalarFP.ToIntScaled.byWidth ScalarFpToFixed.scaledByWidth
    Forms.ScalarFP.ToIntScaled.accept ScalarFpToFixed.scaledAccept
    Forms.ScalarFP.ToIntScaled.reject FpKit.eodInvalid
    Forms.ScalarFP.ToInt.programScaled FpToIntValue.programScaled
  rcases ScalarFpKit.bit1_cases sf with rfl | rfl
  · simp (config := {decide := true}) only [↓reduceIte]
    split
    · rw [toInt_programCore_eq]; rfl
    · rfl
  · simp (config := {decide := true}) only [↓reduceIte]
    rw [toInt_programCore_eq]; rfl

private theorem simdScaled_byFormat_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] (bti vector wide unsigned : Bool)
    (d n : Fin 32) (fmt : Forms.ScalarFP.Format) (f : Forms.ScalarFP.SimdToFixed.Fraction fmt) :
    Forms.ScalarFP.SimdScaledToFixed.byFormat real bti vector wide unsigned d n fmt f =
    SimdFpScaledToFixed.byFormat real bti vector wide unsigned d n (toFormat fmt)
      (by cases fmt <;> exact f) := by
  cases vector <;> cases wide <;> cases fmt <;> (
    unfold Forms.ScalarFP.SimdScaledToFixed.byFormat SimdFpScaledToFixed.byFormat
      Forms.ScalarFP.SimdScaledToFixed.accepted SimdFpScaledToFixed.accepted
      Forms.ScalarFP.SimdScaledToFixed.reject FpKit.eodInvalid
      Forms.ScalarFP.SimdToFixed.scaledProgram FpSimdToFixedValue.scaledProgram
    dsimp only [toFormat]
    simp only [simdToFixed_programAt_eq]
    rfl)

private def mapSel : (Σ f : Forms.ScalarFP.Format, Forms.ScalarFP.SimdToFixed.Fraction f) →
    (Σ f : FpKit.Format, FpSimdToFixedValue.Fraction f)
  | ⟨.half, f⟩ => ⟨.half, f⟩
  | ⟨.single, f⟩ => ⟨.single, f⟩
  | ⟨.double, f⟩ => ⟨.double, f⟩

private theorem simdScaled_sel_eq (hi : BitVec 4) (lo : BitVec 3) :
    (Forms.ScalarFP.SimdScaledToFixed.selection hi lo).map mapSel =
    SimdFpScaledToFixed.selection hi lo := by
  unfold Forms.ScalarFP.SimdScaledToFixed.selection SimdFpScaledToFixed.selection
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

public theorem simdScaled_converted_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] (bti vector wide unsigned : Bool)
    (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    Forms.ScalarFP.SimdScaledToFixed.converted real bti vector wide unsigned d n hi lo =
    SimdFpScaledToFixed.converted real bti vector wide unsigned d n hi lo := by
  unfold Forms.ScalarFP.SimdScaledToFixed.converted SimdFpScaledToFixed.converted
    Forms.ScalarFP.SimdScaledToFixed.reject FpKit.eodInvalid
  split
  · rfl
  · have hsel := simdScaled_sel_eq hi lo
    cases h : Forms.ScalarFP.SimdScaledToFixed.selection hi lo with
    | none =>
      rw [h] at hsel; simp only [Option.map] at hsel; rw [← hsel]; rfl
    | some p =>
      rcases p with ⟨fmt, f⟩
      rw [h] at hsel; simp only [Option.map] at hsel; rw [← hsel]
      cases fmt
      · dsimp only [toFormat]
        rw [simdScaled_byFormat_eq]; rfl
      · dsimp only [toFormat]
        exact simdScaled_byFormat_eq real bti vector wide unsigned d n .single f
      · dsimp only [toFormat]
        exact simdScaled_byFormat_eq real bti vector wide unsigned d n .double f

end IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
