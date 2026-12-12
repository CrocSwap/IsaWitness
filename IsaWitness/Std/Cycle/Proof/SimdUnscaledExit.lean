/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SimdFixedExit
public import IsaWitness.Std.Cycle.Proof.FaultCase387
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import all IsaWitness.Std.Forms.ScalarFP.SimdToFixed
public import IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdFromFixed.Defs
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace AccessExit
variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem unscaledFromCore [SailReal.Laws real] (fmt : Format) {w : Nat}
    (g : SimdToFixed.Geometry fmt w)
    (unsigned : Bool) (d n : Fin 32) :
    AccessExit W x (SimdFromFixed.unscaledProgram (real := real) fmt g unsigned d n) := by
  unfold SimdFromFixed.unscaledProgram
  apply checkAdvSimd
  apply of_fpStop
  apply FpStop.peek
  intro op
  apply FpStop.peek
  intro fpcr
  have lanes (seed : BitVec 128) :
      FpStop (SimdFromFixed.laneProgram (real := real) fmt g (SimdFromFixed.zeroFraction fmt) unsigned fpcr op d seed) := by
    unfold SimdFromFixed.laneProgram
    apply FpStop.rangeTransfer
    · intro i acc next hnext
      unfold SimdFromFixed.stepProg SimdFromFixed.compute
      apply FpOnly.lower
      · apply FpOnly.integerToFloatAt
      · intro v; apply hnext
    · intro final; exact FpStop.writeV _ _
  have result (b : Bool) :
      FpStop (SimdFromFixed.unscaledResultProg (real := real) fmt g unsigned fpcr op d b) := by
    unfold SimdFromFixed.unscaledResultProg
    split
    · exact FpStop.peek fun seed => FpStop.control.bump (lanes seed)
    · exact FpStop.control.bump (lanes _)
  unfold SimdFromFixed.unscaledMergeProg
  intro x s hs e t hr
  split at hr
  · exact FpStop.merging (fun _ => fpcr) result hs hr
  · exact result false hs hr

theorem unscaledFromFixed (R : Type) [SailReal R] [SailReal.Laws R]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (fmt : Format) :
    AccessExit W x (SimdUnscaledFromFixed.converted R bti vector wide unsigned d n fmt) := by
  have bad : AccessExit W x (SimdUnscaledFromFixed.reject bti) := eodW bti AccessExit.undefined
  have width (f : Format) :
      AccessExit W x (SimdUnscaledFromFixed.byFormat R bti vector wide unsigned d n f) := by
    apply SimdUnscaledFromFixed.byFormat_property (AccessExit W x)
    · intro w g
      exact eodW bti (unscaledFromCore (real := R) f g unsigned d n)
    · exact bad
  cases fmt
  · exact closed.test (width .half) bad
  · exact width .single
  · exact width .double

end AccessExit

private theorem accessScvtfScalarHalf : AccessForm SimdUnscaledFromFixed.ScvtfScalarHalf.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.ScvtfScalarHalf.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.ScvtfScalarHalf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.ScvtfScalarHalf.body R b v)
  unfold SimdUnscaledFromFixed.ScvtfScalarHalf.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessScvtfScalarFloat : AccessForm SimdUnscaledFromFixed.ScvtfScalarFloat.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.ScvtfScalarFloat.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.ScvtfScalarFloat.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.ScvtfScalarFloat.body R b v)
  unfold SimdUnscaledFromFixed.ScvtfScalarFloat.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessScvtfVectorHalf : AccessForm SimdUnscaledFromFixed.ScvtfVectorHalf.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.ScvtfVectorHalf.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.ScvtfVectorHalf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.ScvtfVectorHalf.body R b v)
  unfold SimdUnscaledFromFixed.ScvtfVectorHalf.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessScvtfVectorFloat : AccessForm SimdUnscaledFromFixed.ScvtfVectorFloat.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.ScvtfVectorFloat.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.ScvtfVectorFloat.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.ScvtfVectorFloat.body R b v)
  unfold SimdUnscaledFromFixed.ScvtfVectorFloat.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessUcvtfScalarHalf : AccessForm SimdUnscaledFromFixed.UcvtfScalarHalf.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.UcvtfScalarHalf.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.UcvtfScalarHalf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.UcvtfScalarHalf.body R b v)
  unfold SimdUnscaledFromFixed.UcvtfScalarHalf.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessUcvtfScalarFloat : AccessForm SimdUnscaledFromFixed.UcvtfScalarFloat.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.UcvtfScalarFloat.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.UcvtfScalarFloat.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.UcvtfScalarFloat.body R b v)
  unfold SimdUnscaledFromFixed.UcvtfScalarFloat.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessUcvtfVectorHalf : AccessForm SimdUnscaledFromFixed.UcvtfVectorHalf.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.UcvtfVectorHalf.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.UcvtfVectorHalf.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.UcvtfVectorHalf.body R b v)
  unfold SimdUnscaledFromFixed.UcvtfVectorHalf.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

private theorem accessUcvtfVectorFloat : AccessForm SimdUnscaledFromFixed.UcvtfVectorFloat.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdUnscaledFromFixed.UcvtfVectorFloat.Fields at v
  refine AccessExit.realCases (D := SimdUnscaledFromFixed.UcvtfVectorFloat.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdUnscaledFromFixed.UcvtfVectorFloat.body R b v)
  unfold SimdUnscaledFromFixed.UcvtfVectorFloat.body
  rw [Case.ofLawful_prog]
  apply AccessExit.unscaledFromFixed

@[expose] noncomputable def formsSimdUnscaled : List Form :=
  [SimdUnscaledFromFixed.ScvtfScalarHalf.form,
   SimdUnscaledFromFixed.ScvtfScalarFloat.form,
   SimdUnscaledFromFixed.ScvtfVectorHalf.form,
   SimdUnscaledFromFixed.ScvtfVectorFloat.form,
   SimdUnscaledFromFixed.UcvtfScalarHalf.form,
   SimdUnscaledFromFixed.UcvtfScalarFloat.form,
   SimdUnscaledFromFixed.UcvtfVectorHalf.form,
   SimdUnscaledFromFixed.UcvtfVectorFloat.form]

theorem checkedSimdUnscaled : CheckedAccess formsSimdUnscaled := by
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.ScvtfScalarHalf.witness) rfl accessScvtfScalarHalf ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.ScvtfScalarFloat.witness) rfl accessScvtfScalarFloat ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.ScvtfVectorHalf.witness) rfl accessScvtfVectorHalf ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.ScvtfVectorFloat.witness) rfl accessScvtfVectorFloat ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.UcvtfScalarHalf.witness) rfl accessUcvtfScalarHalf ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.UcvtfScalarFloat.witness) rfl accessUcvtfScalarFloat ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.UcvtfVectorHalf.witness) rfl accessUcvtfVectorHalf ?_
  refine CheckedAccess.cons (w := SimdUnscaledFromFixed.UcvtfVectorFloat.witness) rfl accessUcvtfVectorFloat ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
