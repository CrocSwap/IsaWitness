/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeRound
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.ScalarFpConvFromFixedBridge`:
    `EffectsEq` + `Prog` bridges for all 16 FromInt / SimdFromFixed forms (D1111) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeRound
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.VectorKit

private theorem scaledInteger_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (fraction : Nat) (n : Int) :
    Forms.ScalarFP.Convert.scaledInteger (real := real) fraction n =
    FpConvertValue.scaledInteger (real := real) fraction n := by
  cases fraction <;> rfl

public theorem integerToFloatAt_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize)
    (unsigned : Bool) (x : BitVec size.bits) (fpcr : BitVec 64)
    (fraction : Forms.ScalarFP.Convert.Fraction size) :
    ∀ k, (Forms.ScalarFP.Convert.integerToFloatAt (real := real) fmt size unsigned x fpcr
        fraction).lower k =
      (FpConvertValue.integerToFloatAt (real := real) (toFormat fmt) (toIntSize size) unsigned
        (by cases size <;> exact x) fpcr (by cases size <;> exact fraction)).lower
        (fun v => k (by cases fmt <;> exact v)) := by
  cases fmt <;> cases size <;> (
    unfold Forms.ScalarFP.Convert.integerToFloatAt FpConvertValue.integerToFloatAt
    dsimp only [toFormat, toIntSize]
    simp only [scaledInteger_eq]
    intro k
    refine effectsEq_bump 899 ?_ k
    refine effectsEq_dite ?_ ?_
    · intro _; exact effectsEq_pure _
    · intro _; exact round_eq _ _ _ _ _ _ _)

private theorem readInt_eq (size : Forms.ScalarFP.Convert.IntSize) (n : BitVec 5) :
    Forms.ScalarFP.Convert.readInt size n =
    (by cases size <;> rfl : (ArmFull.Regs → BitVec size.bits) =
      (ArmFull.Regs → BitVec (toIntSize size).bits)) ▸
      FpConvertValue.readInt (toIntSize size) n := by
  cases size <;> rfl

private theorem seedAt_eq (d : Fin 32) (merge : Bool) :
    Forms.ScalarFP.Convert.seedAt d merge = FpConvertValue.seedAt d merge := by
  cases merge <;> rfl

private theorem convWriteback_eq (fmt : Forms.ScalarFP.Format) (d : Fin 32)
    (merge : Bool) (seed : BitVec 128) :
    Forms.ScalarFP.Convert.writeback fmt d merge seed =
    (by cases fmt <;> rfl : (BitVec fmt.bits → Prog) = (BitVec (toFormat fmt).bits → Prog)) ▸
      FpConvertValue.writeback (toFormat fmt) d merge seed := by
  cases fmt <;> cases merge <;> (
    funext v
    unfold Forms.ScalarFP.Convert.writeback FpConvertValue.writeback
    dsimp only [toFormat]
    try (rw [vectorLanes_insert_eq]; rfl)
    try rfl)

public theorem convert_programAt_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) (size : Forms.ScalarFP.Convert.IntSize)
    (d : Fin 32) (n : BitVec 5) (unsigned : Bool) (first last : Nat)
    (fraction : Forms.ScalarFP.Convert.Fraction size) :
    Forms.ScalarFP.Convert.programAt (real := real) fmt size d n unsigned first last fraction =
    FpConvertValue.programAt (real := real) (toFormat fmt) (toIntSize size) d n unsigned
      first last (by cases size <;> exact fraction) := by
  cases fmt <;> cases size <;> (
    unfold Forms.ScalarFP.Convert.programAt FpConvertValue.programAt
      Forms.ScalarFP.Convert.transfer FpConvertValue.transfer
    dsimp only [toFormat, toIntSize]
    have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
    apply checkFpen_eq; rw [hfpcr]
    apply congrArg (Prog.peek _); funext fpcr
    refine askMerging_eq (fun _ => fpcr) (fun merge => ?_)
    apply bumps_eq
    have hrw : Forms.ScalarFP.Convert.readInt .word n = FpConvertValue.readInt .word n := rfl
    have hrd : Forms.ScalarFP.Convert.readInt .doubleword n =
        FpConvertValue.readInt .doubleword n := rfl
    try rw [hrw]
    try rw [hrd]
    apply congrArg (Prog.peek _); funext x
    rw [seedAt_eq]
    apply congrArg (Prog.peek _); funext seed
    try (have hwb := convWriteback_eq .half d merge seed; dsimp only [toFormat] at hwb; rw [hwb])
    try (have hwb := convWriteback_eq .single d merge seed; dsimp only [toFormat] at hwb; rw [hwb])
    try (have hwb := convWriteback_eq .double d merge seed; dsimp only [toFormat] at hwb; rw [hwb])
    exact integerToFloatAt_eq _ _ _ _ _ _ _)

public theorem fromIntScaled_byWidth_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real] (bti : Bool)
    (fmt : Forms.ScalarFP.Format) (unsigned : Bool) (d : Fin 32) (n : BitVec 5)
    (sf : BitVec 1) (scale : BitVec 6) :
    Forms.ScalarFP.FromIntScaled.byWidth real bti fmt unsigned d n sf scale =
    ScalarFpFromInt.scaledByWidth real bti (toFormat fmt) unsigned d n sf scale := by
  unfold Forms.ScalarFP.FromIntScaled.byWidth ScalarFpFromInt.scaledByWidth
    Forms.ScalarFP.FromIntScaled.accept ScalarFpFromInt.scaledAccept
    Forms.ScalarFP.FromIntScaled.reject FpKit.eodInvalid
    Forms.ScalarFP.Convert.programScaled FpConvertValue.programScaled
  rcases ScalarFpKit.bit1_cases sf with rfl | rfl
  · simp (config := {decide := true}) only [↓reduceIte]
    split
    · rw [convert_programAt_eq]; rfl
    · rfl
  · simp (config := {decide := true}) only [↓reduceIte]
    rw [convert_programAt_eq]; rfl

public def toSimdFromFrac : {fmt : Forms.ScalarFP.Format} →
    Forms.ScalarFP.SimdFromFixed.Fraction fmt → FpSimdFromFixedValue.Fraction (toFormat fmt)
  | .half, f => f
  | .single, f => f
  | .double, f => f

private theorem simdFromStepProg_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) {w : Nat} (fraction : Forms.ScalarFP.SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (fpcr : BitVec 64) (operand : BitVec w) (i : Nat) (acc : BitVec 128)
    (k : BitVec 128 → Prog) :
    Forms.ScalarFP.SimdFromFixed.stepProg (real := real) fmt fraction unsigned fpcr operand i
      acc k =
    FpSimdFromFixedValue.stepProg (real := real) (toFormat fmt) (toSimdFromFrac fraction)
      unsigned fpcr operand i acc k := by
  cases fmt
  · unfold Forms.ScalarFP.SimdFromFixed.stepProg FpSimdFromFixedValue.stepProg
      Forms.ScalarFP.SimdFromFixed.compute FpSimdFromFixedValue.compute
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 16 => k (Forms.Impl.VectorLanes.insert acc i 16 v)) =
        (fun v : BitVec 16 => k (Std.VectorLanes.insert acc i 16 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact integerToFloatAt_eq .half .word unsigned _ fpcr _ _
  · unfold Forms.ScalarFP.SimdFromFixed.stepProg FpSimdFromFixedValue.stepProg
      Forms.ScalarFP.SimdFromFixed.compute FpSimdFromFixedValue.compute
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 32 => k (Forms.Impl.VectorLanes.insert acc i 32 v)) =
        (fun v : BitVec 32 => k (Std.VectorLanes.insert acc i 32 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact integerToFloatAt_eq .single .word unsigned _ fpcr _ _
  · unfold Forms.ScalarFP.SimdFromFixed.stepProg FpSimdFromFixedValue.stepProg
      Forms.ScalarFP.SimdFromFixed.compute FpSimdFromFixedValue.compute
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    rw [vectorLanes_element_eq]
    have hins : (fun v : BitVec 64 => k (Forms.Impl.VectorLanes.insert acc i 64 v)) =
        (fun v : BitVec 64 => k (Std.VectorLanes.insert acc i 64 v)) := by
      funext v; rw [vectorLanes_insert_eq]
    rw [hins]
    exact integerToFloatAt_eq .double .doubleword unsigned _ fpcr _ _

private theorem writeV_eq' (d : Fin 32) (v : BitVec 128) :
    Forms.Impl.SimdReg.writeV d (fun _ => v) = Std.SimdReg.writeV d (fun _ => v) := rfl

private theorem lanes_eq' {fmt : Forms.ScalarFP.Format} {w : Nat}
    (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w) :
    g.lanes = (toToFixedGeom g).lanes := by
  cases g with
  | scalar => cases fmt <;> rfl
  | vectorHalf wide => cases wide <;> rfl
  | vectorSingle wide => cases wide <;> rfl
  | vectorDouble => rfl

public theorem simdFromFixed_programAt_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (site : Nat) (fmt : Forms.ScalarFP.Format) {w : Nat}
    (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w)
    (fraction : Forms.ScalarFP.SimdFromFixed.Fraction fmt) (unsigned : Bool) (d n : Fin 32) :
    Forms.ScalarFP.SimdFromFixed.programAt (real := real) site fmt g fraction unsigned d n =
    FpSimdFromFixedValue.programAt (real := real) site (toFormat fmt) (toToFixedGeom g)
      (toSimdFromFrac fraction) unsigned d n := by
  unfold Forms.ScalarFP.SimdFromFixed.programAt FpSimdFromFixedValue.programAt
    Forms.ScalarFP.SimdFromFixed.mergeProg FpSimdFromFixedValue.mergeProg
    Forms.ScalarFP.SimdFromFixed.resultProg FpSimdFromFixedValue.resultProg
    Forms.ScalarFP.SimdFromFixed.laneProgram FpSimdFromFixedValue.laneProgram
  apply checkAdvSimd_eq
  have hread : Forms.Impl.SimdReg.readV n w = Std.SimdReg.readV n w := rfl
  have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
  have hlanes := lanes_eq' g
  rw [hread]
  apply congrArg (Prog.peek _); funext operand
  apply congrArg (Prog.bump _)
  rw [hfpcr]
  apply congrArg (Prog.peek _); funext fpcr
  rw [hlanes]
  split
  · refine askMerging_eq (fun _ => fpcr) (fun merge => ?_)
    cases merge
    · exact rangeTransfer_congr _ (fun i a next => simdFromStepProg_eq fmt _ _ _ _ _ _ _) _
        (fun final => writeV_eq' d final)
    · have hreadD : Forms.Impl.SimdReg.readV d 128 = Std.SimdReg.readV d 128 := rfl
      rw [hreadD]
      apply congrArg (Prog.peek _); funext init
      exact rangeTransfer_congr _ (fun i a next => simdFromStepProg_eq fmt _ _ _ _ _ _ _) _
        (fun final => writeV_eq' d final)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact rangeTransfer_congr _ (fun i a next => simdFromStepProg_eq fmt _ _ _ _ _ _ _) _
      (fun final => writeV_eq' d final)

public theorem simdFromFixed_unscaledProgram_eq {real : Type}
    [IsaWitness.ModelIface.Model.SailReal real] [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (fmt : Forms.ScalarFP.Format) {w : Nat} (g : Forms.ScalarFP.SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) :
    Forms.ScalarFP.SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n =
    FpSimdFromFixedValue.unscaledProgram (real := real) (toFormat fmt) (toToFixedGeom g)
      unsigned d n := by
  unfold Forms.ScalarFP.SimdFromFixed.unscaledProgram FpSimdFromFixedValue.unscaledProgram
    Forms.ScalarFP.SimdFromFixed.unscaledMergeProg FpSimdFromFixedValue.unscaledMergeProg
    Forms.ScalarFP.SimdFromFixed.unscaledResultProg FpSimdFromFixedValue.unscaledResultProg
    Forms.ScalarFP.SimdFromFixed.laneProgram FpSimdFromFixedValue.laneProgram
  apply checkAdvSimd_eq
  have hread : Forms.Impl.SimdReg.readV n w = Std.SimdReg.readV n w := rfl
  have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
  have hlanes := lanes_eq' g
  rw [hread]
  apply congrArg (Prog.peek _); funext operand
  rw [hfpcr]
  apply congrArg (Prog.peek _); funext fpcr
  rw [hlanes]
  split
  · refine askMerging_eq (fun _ => fpcr) (fun merge => ?_)
    cases merge
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply congrArg (Prog.bump 4761)
      exact rangeTransfer_congr _ (fun i a next => by
        cases fmt <;> exact simdFromStepProg_eq _ _ _ _ _ _ _ _) _
        (fun final => writeV_eq' d final)
    · simp only [↓reduceIte]
      have hreadD : Forms.Impl.SimdReg.readV d 128 = Std.SimdReg.readV d 128 := rfl
      rw [hreadD]
      apply congrArg (Prog.peek _); funext init
      apply congrArg (Prog.bump 4761)
      exact rangeTransfer_congr _ (fun i a next => by
        cases fmt <;> exact simdFromStepProg_eq _ _ _ _ _ _ _ _) _
        (fun final => writeV_eq' d final)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Prog.bump 4761)
    exact rangeTransfer_congr _ (fun i a next => by
      cases fmt <;> exact simdFromStepProg_eq _ _ _ _ _ _ _ _) _
      (fun final => writeV_eq' d final)


private theorem simdUnscaled_byFormat_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Forms.ScalarFP.Format) :
    Forms.ScalarFP.SimdUnscaledFromFixed.byFormat real bti vector wide unsigned d n fmt =
    SimdFpFromFixed.unscaledByFormat real bti vector wide unsigned d n (toFormat fmt) := by
  unfold Forms.ScalarFP.SimdUnscaledFromFixed.byFormat SimdFpFromFixed.unscaledByFormat
    Forms.ScalarFP.SimdUnscaledFromFixed.accepted SimdFpFromFixed.unscaledAccept
    Forms.ScalarFP.SimdUnscaledFromFixed.reject FpKit.eodInvalid
  cases vector <;> cases fmt <;> cases wide <;> (
    simp only [toFormat, Bool.false_eq_true, ↓reduceIte]
    try (rw [simdFromFixed_unscaledProgram_eq]; rfl)
    try rfl)

public theorem simdUnscaled_converted_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Forms.ScalarFP.Format) :
    Forms.ScalarFP.SimdUnscaledFromFixed.converted real bti vector wide unsigned d n fmt =
    SimdFpFromFixed.unscaledBody real bti vector wide unsigned d n (toFormat fmt) := by
  unfold Forms.ScalarFP.SimdUnscaledFromFixed.converted SimdFpFromFixed.unscaledBody
    Forms.ScalarFP.SimdUnscaledFromFixed.reject FpKit.eodInvalid
  cases fmt <;> (
    dsimp only [toFormat]
    rw [simdUnscaled_byFormat_eq]
    rfl)

private theorem simdScaled_byFormat_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Forms.ScalarFP.Format)
    (frac : Forms.ScalarFP.SimdFromFixed.Fraction fmt) :
    Forms.ScalarFP.SimdScaledFromFixed.byFormat real bti vector wide unsigned d n fmt frac =
    SimdFpFromFixed.scaledByFormat real bti vector wide unsigned d n (toFormat fmt)
      (toSimdFromFrac frac) := by
  unfold Forms.ScalarFP.SimdScaledFromFixed.byFormat SimdFpFromFixed.scaledByFormat
    Forms.ScalarFP.SimdScaledFromFixed.accepted SimdFpFromFixed.scaledAccept
    Forms.ScalarFP.SimdScaledFromFixed.reject FpKit.eodInvalid
    Forms.ScalarFP.SimdFromFixed.program FpSimdFromFixedValue.program
  cases vector <;> cases fmt <;> cases wide <;> (
    simp only [toFormat, Bool.false_eq_true, ↓reduceIte]
    try (rw [simdFromFixed_programAt_eq]; rfl)
    try rfl)

public theorem simdScaled_converted_eq (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    Forms.ScalarFP.SimdScaledFromFixed.converted real bti vector wide unsigned d n hi lo =
    SimdFpFromFixed.scaledBody real bti vector wide unsigned d n hi lo := by
  unfold Forms.ScalarFP.SimdScaledFromFixed.converted SimdFpFromFixed.scaledBody
    Forms.ScalarFP.SimdScaledFromFixed.selection SimdFpFromFixed.selection
    Forms.ScalarFP.SimdScaledFromFixed.reject FpKit.eodInvalid
  split
  · rfl
  · by_cases h2 : hi.toNat < 2
    · simp only [h2, ↓reduceDIte]; rfl
    · by_cases h4 : hi.toNat < 4
      · simp only [h2, h4, ↓reduceDIte]
        rw [simdScaled_byFormat_eq]; rfl
      · by_cases h8 : hi.toNat < 8
        · simp only [h2, h4, h8, ↓reduceDIte]
          exact simdScaled_byFormat_eq _ _ _ _ _ _ _ .single _
        · simp only [h2, h4, h8, ↓reduceDIte]
          exact simdScaled_byFormat_eq _ _ _ _ _ _ _ .double _

end IsaWitness.Release.FormsStep.ScalarFpConvFromFixedBridge
