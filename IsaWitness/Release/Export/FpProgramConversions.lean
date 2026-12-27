/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpProgram

/-! # User L2 (M9) FP-only scalar and SIMD conversions. -/

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Export.Proof.Faults

namespace FpProgram
variable {real : Type} [SailReal real]

theorem toInt (sz : Convert.IntSize) (d : BitVec 5) (v : BitVec sz.bits) :
    FpProgram (Forms.ScalarFP.ToInt.writeback sz d v) := .finish (toInt_returns sz d v)

theorem javascript (d : BitVec 5) (r : JavaScriptToInt.Result) :
    FpProgram (JavaScriptToInt.finish d r) := .finish (javascript_returns d r)

theorem convert (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) : FpProgram (Convert.writeback fmt d merge seed v) :=
  .finish (convert_returns fmt d merge seed v)

theorem toIntTransfer (fmt : Format) (size : Convert.IntSize) (d : BitVec 5) (n : Fin 32)
    (unsigned : Bool) (fpcr : BitVec 64) (mode : ToFixed.Rounding) (first last fraction : Nat) :
    FpProgram (Forms.ScalarFP.ToInt.transfer (real := real) fmt size d n unsigned fpcr mode
      first last fraction) := by
  unfold Forms.ScalarFP.ToInt.transfer
  exact IsaWitness.Release.Export.Access.FpProgram.control.bumps _ (IsaWitness.Release.Export.Access.FpProgram.peek fun source => IsaWitness.Release.Export.Access.FpProgram.lower
    (FpOnly.convertAt (real := real) fmt size unsigned source fpcr mode fraction)
    (IsaWitness.Release.Export.Access.FpProgram.toInt size d))

theorem javascriptTransfer (d : BitVec 5) (n : Fin 32) (fpcr : BitVec 64) :
    FpProgram (JavaScriptToInt.transfer (real := real) d n fpcr) := by
  unfold JavaScriptToInt.transfer
  exact IsaWitness.Release.Export.Access.FpProgram.control.bumps _ (IsaWitness.Release.Export.Access.FpProgram.peek fun x =>
    IsaWitness.Release.Export.Access.FpProgram.lower (FpOnly.javascript (real := real) x fpcr) (IsaWitness.Release.Export.Access.FpProgram.javascript d))

variable [SailReal.Laws real]
theorem fromIntTransfer (fmt : Format) (size : Convert.IntSize) (d : Fin 32)
    (n : BitVec 5) (unsigned merge : Bool) (fpcr : BitVec 64) (first last : Nat)
    (fraction : Convert.Fraction size) :
    FpProgram (Convert.transfer (real := real) fmt size d n unsigned merge fpcr
      first last fraction) := by
  unfold Convert.transfer
  exact IsaWitness.Release.Export.Access.FpProgram.control.bumps _ (IsaWitness.Release.Export.Access.FpProgram.peek fun x => IsaWitness.Release.Export.Access.FpProgram.peek fun seed =>
    IsaWitness.Release.Export.Access.FpProgram.lower (FpOnly.integerToFloatAt (real := real) fmt size unsigned x fpcr fraction)
      (IsaWitness.Release.Export.Access.FpProgram.convert fmt d merge seed))

theorem widenLane (src dst : Format) {w out : Nat} (op : BitVec w)
    (i : Nat)
    (prior : BitVec out)
    {next : BitVec out → Prog} (h : ∀ v, FpProgram (next v)) :
    FpProgram (SimdWidenFP.laneProgram (real := real) src dst op i prior next) := by
  unfold SimdWidenFP.laneProgram
  exact IsaWitness.Release.Export.Access.FpProgram.fpLane _ _ (fun c => FpOnly.convertPrecision (real := real) src dst _ c)
    fun _ => h _

theorem widen_body (g : SimdWidenFP.Layout) (high : Bool) (d n : Fin 32) :
    FpProgram (.peek (Impl.Forms.VectorArithmetic.Parts.read high n) (fun op =>
      .choose 4241 (.bits 128) (SimdWidenFP.loopProgram (real := real) g op d))) :=
  IsaWitness.Release.Export.Access.FpProgram.peek fun _ => IsaWitness.Release.Export.Access.FpProgram.choose (d := Undef.bits 128) trivial fun _ =>
    IsaWitness.Release.Export.Access.FpProgram.rangeTransfer _ _ _ _ (fun _ _ _ hk => IsaWitness.Release.Export.Access.FpProgram.widenLane _ _ _ _ _ hk)
        fun _ => IsaWitness.Release.Export.Access.FpProgram.writeV _ _

theorem narrow_body (g : SimdNarrowFP.Layout) (high : Bool) (d n : Fin 32) :
    FpProgram (.peek (Impl.SimdReg.readV n 128) (fun op =>
      .choose 4243 (.bits 64) (SimdNarrowFP.loopProgram (real := real) g op high d))) :=
  IsaWitness.Release.Export.Access.FpProgram.peek fun _ => IsaWitness.Release.Export.Access.FpProgram.choose (d := Undef.bits 64) trivial fun _ =>
    IsaWitness.Release.Export.Access.FpProgram.rangeTransfer _ _ _ _ (fun _ _ _ hk => IsaWitness.Release.Export.Access.FpProgram.widenLane _ _ _ _ _ hk)
        fun _ => IsaWitness.Release.Export.Access.FpProgram.writeV _ _

theorem oddWrite (g : SimdOddNarrow.Shape) (d : Fin 32) (merge : Bool) (out : BitVec 128) :
    FpProgram (SimdOddNarrow.write g d merge out) := by
  unfold SimdOddNarrow.write
  split
  · exact IsaWitness.Release.Export.Access.FpProgram.writeV _ _
  · cases g <;> exact IsaWitness.Release.Export.Access.FpProgram.writeV _ _

theorem oddLoop (g : SimdOddNarrow.Shape) (d : Fin 32)
    (operand : BitVec (2 * g.width))
    (fpcr : BitVec 64)
    (merge : Bool) (seed : BitVec 128) :
    FpProgram (SimdOddNarrow.loopProgram (real := real) g d operand fpcr merge seed) := by
  unfold SimdOddNarrow.loopProgram
  refine IsaWitness.Release.Export.Access.FpProgram.rangeTransfer _ _ _ _ (fun _ _ _ hk => ?_) (oddWrite g d merge)
  unfold SimdOddNarrow.stepProg
  exact IsaWitness.Release.Export.Access.FpProgram.lower (FpOnly.convertWithMode (real := real) _ _ _ _ _) fun _ => hk _

theorem odd_body (g : SimdOddNarrow.Shape) (d n : Fin 32) :
    FpProgram (.peek (Impl.SimdReg.readV n (2 * g.width)) (fun operand =>
      .peek fpcrAt (SimdOddNarrow.mergeProg (real := real) g d operand))) := by
  refine IsaWitness.Release.Export.Access.FpProgram.peek fun operand => IsaWitness.Release.Export.Access.FpProgram.peek fun fpcr => ?_
  have res : ∀ merge,
      FpProgram (SimdOddNarrow.resultProg (real := real) g d operand fpcr merge) := by
    intro merge
    unfold SimdOddNarrow.resultProg
    split
    · exact IsaWitness.Release.Export.Access.FpProgram.peek fun _ => oddLoop g d operand fpcr true _
    · exact oddLoop g d operand fpcr false _
  show FpProgram (SimdOddNarrow.mergeProg (real := real) g d operand fpcr)
  unfold SimdOddNarrow.mergeProg
  split
  · exact IsaWitness.Release.Export.Access.FpProgram.merging (fun _ => fpcr) (k := SimdOddNarrow.resultProg (real :=
      real) g d operand fpcr) res
  · exact res false

theorem width (w : SimdWidenFP.Layout) (narrow : SimdNarrowFP.Layout)
    (odd : SimdOddNarrow.Shape) (high : Bool) (d n : Fin 32) :
    FpProgram (.peek (Impl.Forms.VectorArithmetic.Parts.read high n) (fun op =>
      .choose 4241 (.bits 128) (SimdWidenFP.loopProgram (real := real) w op d))) ∧
    FpProgram (.peek (Impl.SimdReg.readV n 128) (fun op =>
      .choose 4243 (.bits 64) (SimdNarrowFP.loopProgram (real := real) narrow op high d))) ∧
    FpProgram (.peek (Impl.SimdReg.readV n (2 * odd.width)) (fun operand =>
      .peek fpcrAt (SimdOddNarrow.mergeProg (real := real) odd d operand))) :=
  ⟨widen_body _ _ _ _, narrow_body _ _ _ _, odd_body _ _ _⟩

end FpProgram
end IsaWitness.Release.Export.Access
