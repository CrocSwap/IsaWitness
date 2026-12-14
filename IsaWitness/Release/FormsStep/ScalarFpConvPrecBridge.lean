/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
public import IsaWitness.Release.FormsStep.ScalarFpBridgeRound
public import IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge

/-! # `Release.FormsStep.ScalarFpConvPrecBridge`:
    `EffectsEq` + `Prog` bridges for the 7 Precision / JsCvt / FmovGen forms (D1111/D1118) -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384

namespace IsaWitness.Release.FormsStep.ScalarFpConvPrecBridge
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep
open IsaWitness.Release.FormsStep.ScalarFpKit
open IsaWitness.Release.FormsStep.ScalarFpBridgeUnpack
open IsaWitness.Release.FormsStep.ScalarFpBridgeSpecial
open IsaWitness.Release.FormsStep.ScalarFpBridgeRound
open IsaWitness.Release.FormsStep.ScalarFpConvToFixedBridge
open IsaWitness.Release.FormsStep.VectorKit

public def toPrecMode : Forms.ScalarFP.Precision.Mode → FpPrecisionValue.Mode
  | .fpcr => .fpcr
  | .odd => .odd

private theorem convertNaN_eq (src dst : Forms.ScalarFP.Format) (op : BitVec src.bits) :
    ∀ k, (Forms.ScalarFP.Precision.convertNaN src dst op).lower k =
      (FpPrecisionValue.convertNaN (toFormat src) (toFormat dst)
        (by cases src <;> exact op)).lower
        (fun v => k (by cases dst <;> exact v)) := by
  cases src <;> cases dst <;> (
    intro k
    unfold Forms.ScalarFP.Precision.convertNaN FpPrecisionValue.convertNaN
    dsimp only [toFormat]
    refine effectsEq_bump 963 (effectsEq_bump 964 ?_) k
    exact effectsEq_pure _)

private theorem unpackCV_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (src : Forms.ScalarFP.Format) (op : BitVec src.bits) (fpcr : BitVec 64) :
    EffectsEq (Forms.ScalarFP.Precision.unpackCV (real := real) src op fpcr)
      (FpPrecisionValue.unpackCV (real := real) (toFormat src)
        (by cases src <;> exact op) fpcr) := by
  cases src <;> (
    unfold Forms.ScalarFP.Precision.unpackCV FpPrecisionValue.unpackCV
    dsimp only [toFormat]
    exact effectsEq_bump 965 (effectsEq_bump 966 (effectsEq_bump 967
      (unpackBase_eq _ _ _ _))))

private theorem afterUnpack_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (src dst : Forms.ScalarFP.Format) (op : BitVec src.bits) (fpcr : BitVec 64)
    (mode : Forms.ScalarFP.Precision.Mode)
    (p : ArmFull.FPType × BitVec 1 × real)
    (h1 : Forms.ScalarFP.checkedOperand (p.1, p.2.2))
    (h2 : FpUnpackBounds.checkedOperand (p.1, p.2.2)) :
    ∀ k, (Forms.ScalarFP.Precision.afterUnpack src dst op fpcr mode ⟨p, h1⟩).lower k =
      (FpPrecisionValue.afterUnpack (toFormat src) (toFormat dst)
        (by cases src <;> exact op) fpcr (toPrecMode mode) ⟨p, h2⟩).lower
        (fun v => k (by cases dst <;> exact v)) := by
  cases src <;> cases dst <;> (
    intro k
    unfold Forms.ScalarFP.Precision.afterUnpack FpPrecisionValue.afterUnpack
    dsimp only [toFormat]
    refine effectsEq_dite ?_ ?_ k
    · intro _
      refine effectsEq_ite (fun _ => ?_) (fun _ => ?_)
      · refine effectsEq_bind (effectsEq_pure _) (fun res => ?_)
        exact effectsEq_ite
            (fun _ => effectsEq_bind (effectsEq_signal _ _) (fun _ => effectsEq_pure _))
          (fun _ => effectsEq_pure _)
      · refine effectsEq_ite (fun _ => ?_) (fun _ => ?_)
        · refine effectsEq_bind (defaultNaN_eq _ _) (fun res => ?_)
          exact effectsEq_ite
            (fun _ => effectsEq_bind (effectsEq_signal _ _) (fun _ => effectsEq_pure _))
            (fun _ => effectsEq_pure _)
        · refine effectsEq_bind (convertNaN_eq _ _ _) (fun res => ?_)
          exact effectsEq_ite
            (fun _ => effectsEq_bind (effectsEq_signal _ _) (fun _ => effectsEq_pure _))
            (fun _ => effectsEq_pure _)
    · intro _
      refine effectsEq_dite ?_ ?_
      · intro _
        refine effectsEq_ite (fun _ => ?_) (fun _ => ?_)
        · exact effectsEq_bind (effectsEq_signal _ _) (fun _ => effectsEq_pure _)
        · exact effectsEq_pure _
      · intro _
        refine effectsEq_dite ?_ ?_
        · intro _; exact effectsEq_pure _
        · intro _
          have hm : mode.model fpcr = (toPrecMode mode).model fpcr := by
            cases mode <;> rfl
          rw [hm]
          refine effectsEq_bind (round_eq _ _ _ _ _ _ _) (fun res => ?_)
          refine effectsEq_bind (processDenorms_eq _ _ _ _) (fun _ => effectsEq_pure _))

private theorem checkedOperand_iff {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (p : ArmFull.FPType × real) :
    Forms.ScalarFP.checkedOperand p ↔ FpUnpackBounds.checkedOperand p := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun hf => ?_, fun hf => h2 hf⟩
    obtain ⟨⟨a, b, c, d, e, f⟩⟩ := h1 hf
    exact ⟨⟨a, b, c, d, e, f⟩⟩
  · intro ⟨h1, h2⟩
    refine ⟨fun hf => ?_, fun hf => h2 hf⟩
    obtain ⟨⟨a, b, c, d, e, f⟩⟩ := h1 hf
    exact ⟨⟨a, b, c, d, e, f⟩⟩

public theorem prec_convertWithMode_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (src dst : Forms.ScalarFP.Format) (op : BitVec src.bits) (fpcr : BitVec 64)
    (mode : Forms.ScalarFP.Precision.Mode) :
    ∀ k, (Forms.ScalarFP.Precision.convertWithMode (real := real) src dst op fpcr mode).lower k =
      (FpPrecisionValue.convertWithMode (real := real) (toFormat src) (toFormat dst)
        (by cases src <;> exact op) fpcr (toPrecMode mode)).lower
        (fun v => k (by cases dst <;> exact v)) := by
  cases src <;> cases dst <;> (
    intro k
    unfold Forms.ScalarFP.Precision.convertWithMode FpPrecisionValue.convertWithMode
      Forms.ScalarFP.Precision.convertBody FpPrecisionValue.convertBody
    dsimp only [toFormat]
    refine effectsEq_bump 968 (effectsEq_bump 969 (effectsEq_bump 970 (effectsEq_bump 971 ?_))) k
    exact effectsEq_refine_bind (unpackCV_eq _ _ _) (fun p => checkedOperand_iff (p.1, p.2.2))
      (fun p h1 h2 => afterUnpack_eq _ _ _ _ _ p h1 h2))

public theorem prec_program_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (src dst : Forms.ScalarFP.Format) (d n : Fin 32) :
    Forms.ScalarFP.Precision.program (real := real) src dst d n =
    FpPrecisionValue.program (real := real) (toFormat src) (toFormat dst) d n := by
  cases src <;> cases dst <;> (
    unfold Forms.ScalarFP.Precision.program FpPrecisionValue.program
      Forms.ScalarFP.Precision.convert FpPrecisionValue.convert
    dsimp only [toFormat]
    exact calculation_eq _ d d _ _ rfl _ _ (fun op fpcr =>
      prec_convertWithMode_eq _ _ op fpcr .fpcr))

public def toWidenLayout :
    Forms.ScalarFP.SimdWidenFP.Layout → FpSimdPrecisionValue.Widen.Layout
  | .halfToSingle => .halfToSingle
  | .singleToDouble => .singleToDouble

public def toNarrowLayout :
    Forms.ScalarFP.SimdNarrowFP.Layout → FpSimdPrecisionValue.Narrow.Layout
  | .singleToHalf => .singleToHalf
  | .doubleToSingle => .doubleToSingle

public def toOddShape :
    Forms.ScalarFP.SimdOddNarrow.Shape → FpSimdPrecisionValue.OddNarrow.Shape
  | .scalar => .scalar
  | .vector h => .vector h

private theorem writeV_eq' {w : Nat} (d : Fin 32) (f : IsaWitness.ModelIface.Model.Regs →
    BitVec w) :
    Forms.Impl.SimdReg.writeV d f = Std.SimdReg.writeV d f := rfl

private theorem partsRead_eq (high : Bool) (n : Fin 32) :
    Forms.VectorArithmetic.Parts.read high n = FpSimdPrecisionValue.Parts.read high n := by
  cases high <;> funext r <;> (
    unfold Forms.VectorArithmetic.Parts.read FpSimdPrecisionValue.Parts.read
    try rw [vectorLanes_element_eq]
    rfl)

private theorem partsWrite_eq (high : Bool) (d : Fin 32) (v : BitVec 64) :
    Forms.VectorArithmetic.Parts.write high d v = FpSimdPrecisionValue.Parts.write high d v := by
  cases high <;> funext r <;> (
    unfold Forms.VectorArithmetic.Parts.write FpSimdPrecisionValue.Parts.write
    try rw [vectorLanes_insert_eq]
    rfl)

private theorem simdLaneProg_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (src dst : Forms.ScalarFP.Format) {w o : Nat} (operand : BitVec w) (i : Nat)
    (acc : BitVec o) (next : BitVec o → Prog) :
    Forms.ScalarFP.SimdWidenFP.laneProgram (real := real) src dst operand i acc next =
    FpSimdPrecisionValue.laneProgram (real := real) (toFormat src) (toFormat dst)
      operand i acc next := by
  cases src <;> cases dst <;> (
    unfold Forms.ScalarFP.SimdWidenFP.laneProgram FpSimdPrecisionValue.laneProgram
      Forms.ScalarFP.Precision.convert FpPrecisionValue.convert
    dsimp only [toFormat, Forms.ScalarFP.Format.bits, FpKit.Format.bits]
    have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
    rw [hfpcr]
    apply congrArg (Prog.peek _); funext fpcr
    rw [vectorLanes_element_eq]
    have hins (m : Nat) : (fun v : BitVec m => next (Forms.Impl.VectorLanes.insert acc i m v)) =
        (fun v : BitVec m => next (Std.VectorLanes.insert acc i m v)) :=
      funext fun v => congrArg next (vectorLanes_insert_eq acc i m v)
    rw [hins]
    exact prec_convertWithMode_eq _ _ _ fpcr .fpcr _)

public theorem simdWiden_program_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (g : Forms.ScalarFP.SimdWidenFP.Layout) (high : Bool) (d n : Fin 32) :
    Forms.ScalarFP.SimdWidenFP.program (real := real) g high d n =
    FpSimdPrecisionValue.Widen.program (real := real) (toWidenLayout g) high d n := by
  cases g <;> (
    unfold Forms.ScalarFP.SimdWidenFP.program FpSimdPrecisionValue.Widen.program
      Forms.ScalarFP.SimdWidenFP.loopProgram FpSimdPrecisionValue.Widen.loopProgram
    dsimp only [toWidenLayout, Forms.ScalarFP.SimdWidenFP.Layout.lanes,
      FpSimdPrecisionValue.Widen.Layout.lanes, Forms.ScalarFP.SimdWidenFP.Layout.source,
      FpSimdPrecisionValue.Widen.Layout.source, Forms.ScalarFP.SimdWidenFP.Layout.dest,
      FpSimdPrecisionValue.Widen.Layout.dest]
    apply checkAdvSimd_eq
    rw [partsRead_eq]
    apply congrArg (Prog.peek _); funext op
    apply congrArg (Prog.choose _ _); funext seed
    exact rangeTransfer_congr _ (fun i a next => by
      unfold Forms.ScalarFP.SimdWidenFP.stepProg
      exact simdLaneProg_eq _ _ op i a next) _ (fun final => writeV_eq' d _))

public theorem simdNarrow_program_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (g : Forms.ScalarFP.SimdNarrowFP.Layout) (high : Bool) (d n : Fin 32) :
    Forms.ScalarFP.SimdNarrowFP.program (real := real) g high d n =
    FpSimdPrecisionValue.Narrow.program (real := real) (toNarrowLayout g) high d n := by
  cases g <;> (
    unfold Forms.ScalarFP.SimdNarrowFP.program FpSimdPrecisionValue.Narrow.program
      Forms.ScalarFP.SimdNarrowFP.loopProgram FpSimdPrecisionValue.Narrow.loopProgram
    dsimp only [toNarrowLayout, Forms.ScalarFP.SimdNarrowFP.Layout.lanes,
      FpSimdPrecisionValue.Narrow.Layout.lanes, Forms.ScalarFP.SimdNarrowFP.Layout.source,
      FpSimdPrecisionValue.Narrow.Layout.source, Forms.ScalarFP.SimdNarrowFP.Layout.dest,
      FpSimdPrecisionValue.Narrow.Layout.dest]
    apply checkAdvSimd_eq
    have hread : Forms.Impl.SimdReg.readV n 128 = Std.SimdReg.readV n 128 := rfl
    rw [hread]
    apply congrArg (Prog.peek _); funext op
    apply congrArg (Prog.choose _ _); funext seed
    exact rangeTransfer_congr _ (fun i a next => simdLaneProg_eq _ _ op i a next) _
      (fun final => by rw [partsWrite_eq]; exact writeV_eq' d _))

private theorem oddStepProg_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    {w : Nat} (operand : BitVec w) (fpcr : BitVec 64) (i : Nat) (prior : BitVec 128)
    (next : BitVec 128 → Prog) :
    Forms.ScalarFP.SimdOddNarrow.stepProg (real := real) operand fpcr i prior next =
    FpSimdPrecisionValue.OddNarrow.stepProg (real := real) operand fpcr i prior next := by
  unfold Forms.ScalarFP.SimdOddNarrow.stepProg FpSimdPrecisionValue.OddNarrow.stepProg
  rw [vectorLanes_element_eq]
  have hins : (fun v : BitVec 32 => next (Forms.Impl.VectorLanes.insert prior i 32 v)) =
      (fun v : BitVec 32 => next (Std.VectorLanes.insert prior i 32 v)) := by
    funext v; rw [vectorLanes_insert_eq]
  rw [hins]
  exact prec_convertWithMode_eq .double .single _ fpcr .odd _

private theorem oddWrite_eq (g : Forms.ScalarFP.SimdOddNarrow.Shape) (d : Fin 32)
    (merge : Bool) (out : BitVec 128) :
    Forms.ScalarFP.SimdOddNarrow.write g d merge out =
    FpSimdPrecisionValue.OddNarrow.write (toOddShape g) d merge out := by
  cases merge
  · cases g with
    | scalar =>
      unfold Forms.ScalarFP.SimdOddNarrow.write FpSimdPrecisionValue.OddNarrow.write
      simp only [toOddShape, Bool.false_eq_true, ↓reduceIte]
      have he : (fun _ : IsaWitness.ModelIface.Model.Regs =>
          Forms.Impl.VectorLanes.element out 0 32) =
          (fun _ => Std.VectorLanes.element out 0 32) := by rw [vectorLanes_element_eq]
      rw [he]; exact writeV_eq' d _
    | vector high =>
      unfold Forms.ScalarFP.SimdOddNarrow.write FpSimdPrecisionValue.OddNarrow.write
      simp only [toOddShape, Bool.false_eq_true, ↓reduceIte]
      rw [vectorLanes_element_eq, partsWrite_eq]
      exact writeV_eq' d _
  · unfold Forms.ScalarFP.SimdOddNarrow.write FpSimdPrecisionValue.OddNarrow.write
    simp only [↓reduceIte]
    exact writeV_eq' d _

public theorem simdOddNarrow_program_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    [IsaWitness.ModelIface.Model.SailReal.Laws real]
    (g : Forms.ScalarFP.SimdOddNarrow.Shape) (d n : Fin 32) :
    Forms.ScalarFP.SimdOddNarrow.program (real := real) g d n =
    FpSimdPrecisionValue.OddNarrow.program (real := real) (toOddShape g) d n := by
  cases g with
  | scalar =>
    unfold Forms.ScalarFP.SimdOddNarrow.program FpSimdPrecisionValue.OddNarrow.program
    dsimp only [toOddShape, Forms.ScalarFP.SimdOddNarrow.Shape.width,
      FpSimdPrecisionValue.OddNarrow.Shape.width]
    apply checkAdvSimd_eq
    have hread : Forms.Impl.SimdReg.readV n (2 * 32) = Std.SimdReg.readV n (2 * 32) := rfl
    have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
    rw [hread]; apply congrArg (Prog.peek _); funext op
    rw [hfpcr]; apply congrArg (Prog.peek _); funext fpcr
    unfold Forms.ScalarFP.SimdOddNarrow.mergeProg FpSimdPrecisionValue.OddNarrow.mergeProg
    refine askMerging_eq (fun _ => fpcr) (fun merge => ?_)
    unfold Forms.ScalarFP.SimdOddNarrow.resultProg FpSimdPrecisionValue.OddNarrow.resultProg
    cases merge
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Forms.ScalarFP.SimdOddNarrow.loopProgram FpSimdPrecisionValue.OddNarrow.loopProgram
      exact rangeTransfer_congr _ (fun i a next => oddStepProg_eq op fpcr i a next) _
        (fun final => oddWrite_eq .scalar d false final)
    · simp only [↓reduceIte]
      have hreadD : Forms.Impl.SimdReg.readV d 128 = Std.SimdReg.readV d 128 := rfl
      rw [hreadD]; apply congrArg (Prog.peek _); funext seed
      unfold Forms.ScalarFP.SimdOddNarrow.loopProgram FpSimdPrecisionValue.OddNarrow.loopProgram
      exact rangeTransfer_congr _ (fun i a next => oddStepProg_eq op fpcr i a next) _
        (fun final => oddWrite_eq .scalar d true final)
  | vector high =>
    unfold Forms.ScalarFP.SimdOddNarrow.program FpSimdPrecisionValue.OddNarrow.program
    dsimp only [toOddShape, Forms.ScalarFP.SimdOddNarrow.Shape.width,
      FpSimdPrecisionValue.OddNarrow.Shape.width]
    apply checkAdvSimd_eq
    have hread : Forms.Impl.SimdReg.readV n (2 * 64) = Std.SimdReg.readV n (2 * 64) := rfl
    have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
    rw [hread]; apply congrArg (Prog.peek _); funext op
    rw [hfpcr]; apply congrArg (Prog.peek _); funext fpcr
    unfold Forms.ScalarFP.SimdOddNarrow.mergeProg FpSimdPrecisionValue.OddNarrow.mergeProg
    simp only [Forms.ScalarFP.SimdOddNarrow.Shape.lanes,
      FpSimdPrecisionValue.OddNarrow.Shape.lanes, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    unfold Forms.ScalarFP.SimdOddNarrow.resultProg FpSimdPrecisionValue.OddNarrow.resultProg
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Forms.ScalarFP.SimdOddNarrow.loopProgram FpSimdPrecisionValue.OddNarrow.loopProgram
    exact rangeTransfer_congr _ (fun i a next => oddStepProg_eq op fpcr i a next) _
      (fun final => oddWrite_eq (.vector high) d false final)

private theorem effectsEq_fpException {α : Type} (exc : ArmFull.FPExc) (fpcr : BitVec 64)
    {a₁ : Forms.ScalarFP.Effects α} {a₂ : FpEffects.Effects α} (h : EffectsEq a₁ a₂) :
    EffectsEq (Forms.ScalarFP.Effects.fpException exc fpcr a₁)
      (FpEffects.Effects.fpException exc fpcr a₂) := fun k => by
  have hk := h k
  have hs := effectsEq_signal exc fpcr (fun _ => a₁.lower k)
  change (Forms.ScalarFP.Effects.signal exc fpcr).lower (fun _ => a₁.lower k) =
    (FpEffects.Effects.signal exc fpcr).lower (fun _ => a₂.lower k)
  rw [← hk]; exact hs

private theorem jsComplete_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (op fpcr : BitVec 64) (u : ArmFull.FPType × BitVec 1 × real) :
    EffectsEq (Forms.ScalarFP.JavaScriptToInt.complete op fpcr u)
      (ScalarFpJsCvt.complete op fpcr u) := by
  rcases u with ⟨ty, sgn, val⟩
  unfold Forms.ScalarFP.JavaScriptToInt.complete ScalarFpJsCvt.complete
  dsimp only
  refine effectsEq_ite (fun _ => effectsEq_fpException _ _ ?_) (fun _ => ?_)
  · exact effectsEq_bump 1151 (effectsEq_ite
      (fun _ => effectsEq_fpException _ _ (effectsEq_pure _))
      (fun _ => effectsEq_ite
        (fun _ => effectsEq_fpException _ _ (effectsEq_pure _))
        (fun _ => effectsEq_pure _)))
  · exact effectsEq_bump 1151 (effectsEq_ite
      (fun _ => effectsEq_fpException _ _ (effectsEq_pure _))
      (fun _ => effectsEq_ite
        (fun _ => effectsEq_fpException _ _ (effectsEq_pure _))
        (fun _ => effectsEq_pure _)))

public theorem jsCvt_program_eq {real : Type} [IsaWitness.ModelIface.Model.SailReal real]
    (d : BitVec 5) (n : Fin 32) :
    Forms.ScalarFP.JavaScriptToInt.program (real := real) d n =
    ScalarFpJsCvt.program (real := real) d n := by
  unfold Forms.ScalarFP.JavaScriptToInt.program ScalarFpJsCvt.program
    Forms.ScalarFP.JavaScriptToInt.transfer ScalarFpJsCvt.transfer
  apply checkAdvSimd_eq
  have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
  rw [hfpcr]; apply congrArg (Prog.peek _); funext fpcr
  refine askMerging_eq (fun _ => fpcr) (fun _ => ?_)
  apply bumps_eq
  have hread : Forms.Impl.SimdReg.readV n 64 = Std.SimdReg.readV n 64 := rfl
  rw [hread]; apply congrArg (Prog.peek _); funext op
  unfold Forms.ScalarFP.JavaScriptToInt.computation ScalarFpJsCvt.computation
  refine effectsEq_bump 1148 (effectsEq_bump 1149 (effectsEq_bump 1150 ?_)) _
  refine effectsEq_bind effectsEq_alternate (fun alt => ?_)
  exact effectsEq_bind (unpackWithExceptions_eq .double op fpcr _) (fun u =>
    jsComplete_eq op fpcr u)

public def toFmovKind : Forms.ScalarFP.FmovGen.Kind → FpFmovGenValue.Kind
  | .single => .single
  | .double => .double
  | .halfW => .halfW
  | .halfX => .halfX
  | .top => .top

public theorem fmovGen_program_eq (k : Forms.ScalarFP.FmovGen.Kind)
    (itoF : Bool) (d n : BitVec 5) :
    Forms.ScalarFP.FmovGen.program k itoF d n =
    FpFmovGenValue.program (toFmovKind k) itoF d n := by
  unfold Forms.ScalarFP.FmovGen.program FpFmovGenValue.program
  apply checkFpen_eq
  have hfpcr : Forms.ScalarFP.fpcrAt = FpKit.fpcrAt := rfl
  rw [hfpcr]; apply congrArg (Prog.peek _); funext fpcr
  refine askMerging_eq (fun _ => fpcr) (fun _ => ?_)
  cases itoF
  · cases k <;> (
      unfold Forms.ScalarFP.FmovGen.movBody FpFmovGenValue.movBody
      apply bumps_eq
      simp only [toFmovKind]
      unfold Forms.ScalarFP.FmovGen.readF FpFmovGenValue.readF
      try rw [partsRead_eq]
      try (have hr : Forms.Impl.SimdReg.readV ⟨n.toNat, n.isLt⟩ _ =
          Std.SimdReg.readV ⟨n.toNat, n.isLt⟩ _ := rfl; rw [hr])
      apply congrArg (Prog.peek _); funext v
      rfl)
  · cases k <;> (
      unfold Forms.ScalarFP.FmovGen.movBody FpFmovGenValue.movBody
      apply bumps_eq
      simp only [toFmovKind]
      unfold Forms.ScalarFP.FmovGen.readI FpFmovGenValue.readI
        Forms.ScalarFP.FmovGen.writeF FpFmovGenValue.writeF
      apply congrArg (Prog.peek _); funext x
      try (rw [partsWrite_eq]; rfl)
      rfl)

end IsaWitness.Release.FormsStep.ScalarFpConvPrecBridge
