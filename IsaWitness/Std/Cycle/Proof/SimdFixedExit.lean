/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.GprFpExit
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.FpOnlyLanes
public import IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
public import IsaWitness.Std.Forms.ScalarFP.SimdToFixed
import all IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import all IsaWitness.Std.Forms.ScalarFP.SimdToFixed
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.AccessOrdering

open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace AccessExit
variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem seeRaise (msg : String) : AccessExit W x (.raise fun _ => .Error_See msg) := by
  intro G _ t _ _ u
  refine ⟨fun e he _ _ => ?_, fun he => ?_⟩
  · rw [Prog.run_raise] at he; cases he; rfl
  · rw [Prog.run_raise] at he; cases he

theorem simdFromFixed [SailReal.Laws real] (site : Nat) (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w) (fraction : SimdFromFixed.Fraction fmt)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdFromFixed.programAt (real := real) site fmt g fraction unsigned d n) := by
  unfold SimdFromFixed.programAt
  apply checkAdvSimd
  apply of_fpStop
  apply FpStop.peek
  intro op
  apply FpStop.control.bump
  apply FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdFromFixed.laneProgram (real := real) fmt g fraction unsigned fpcr op d seed) := by
    unfold SimdFromFixed.laneProgram
    apply FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdFromFixed.stepProg SimdFromFixed.compute
      apply FpOnly.lower
      · apply FpOnly.integerToFloatAt
      · intro v; apply hnext
    · intro final; exact FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdFromFixed.resultProg (real := real) fmt g fraction unsigned fpcr op d b) := by
    unfold SimdFromFixed.resultProg
    split
    · exact FpStop.peek lanes
    · exact lanes _
  unfold SimdFromFixed.mergeProg
  intro x s hs e t hr
  split at hr
  · exact FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

theorem simdToFixed (site : Nat) (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w) (fraction : Nat) (mode : ToFixed.Rounding)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdToFixed.programAt (real := real) site fmt g fraction mode unsigned d n) := by
  unfold SimdToFixed.programAt
  apply checkAdvSimd
  apply of_fpStop
  apply FpStop.peek
  intro op
  apply FpStop.control.bump
  apply FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdToFixed.laneProgram (real := real) fmt g fraction mode unsigned fpcr op d seed) := by
    unfold SimdToFixed.laneProgram
    apply FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdToFixed.stepProg
      apply FpOnly.lower
      · apply FpOnly.floatToIntegerScaled
      · intro v; apply hnext
    · intro final; exact FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdToFixed.resultProg (real := real) fmt g fraction mode unsigned fpcr op d b) := by
    unfold SimdToFixed.resultProg
    split
    · exact FpStop.peek lanes
    · exact lanes _
  unfold SimdToFixed.mergeProg
  intro x s hs e t hr
  split at hr
  · exact FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

end AccessExit
end
end IsaWitness.Std.Cycle.Proof
