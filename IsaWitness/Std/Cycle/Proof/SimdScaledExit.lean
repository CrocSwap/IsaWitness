/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SimdFixedExit
public import IsaWitness.Std.Cycle.Proof.FaultCase387
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import all IsaWitness.Std.Forms.ScalarFP.SimdToFixed
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


theorem AccessExit.scaledFromFixed {W : Footprint} {x : State} (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    AccessExit W x (SimdScaledFromFixed.converted real bti vector wide unsigned d n hi lo) := by
  have bad : AccessExit W x (SimdScaledFromFixed.reject bti) := eodW bti AccessExit.undefined
  have width (fmt : Format) (f : SimdFromFixed.Fraction fmt) :
      AccessExit W x (SimdScaledFromFixed.byFormat real bti vector wide unsigned d n fmt f) := by
    apply SimdScaledFromFixed.byFormat_property (AccessExit W x)
    · intro w g
      unfold SimdScaledFromFixed.accepted
      apply eodW
      unfold SimdFromFixed.program
      apply simdFromFixed
    · exact bad
  unfold SimdScaledFromFixed.converted
  split
  · exact seeRaise _
  · split
    · exact bad
    · exact closed.test (width .half _) bad
    · exact width .single _
    · exact width .double _

private theorem accessScvtfScalar : AccessForm SimdScaledFromFixed.ScvtfScalar.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledFromFixed.ScvtfScalar.Fields at v
  refine AccessExit.realCases (D := SimdScaledFromFixed.ScvtfScalar.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledFromFixed.ScvtfScalar.body R b v)
  unfold SimdScaledFromFixed.ScvtfScalar.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledFromFixed

private theorem accessScvtfVector : AccessForm SimdScaledFromFixed.ScvtfVector.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledFromFixed.ScvtfVector.Fields at v
  refine AccessExit.realCases (D := SimdScaledFromFixed.ScvtfVector.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledFromFixed.ScvtfVector.body R b v)
  unfold SimdScaledFromFixed.ScvtfVector.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledFromFixed

private theorem accessUcvtfScalar : AccessForm SimdScaledFromFixed.UcvtfScalar.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledFromFixed.UcvtfScalar.Fields at v
  refine AccessExit.realCases (D := SimdScaledFromFixed.UcvtfScalar.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledFromFixed.UcvtfScalar.body R b v)
  unfold SimdScaledFromFixed.UcvtfScalar.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledFromFixed

private theorem accessUcvtfVector : AccessForm SimdScaledFromFixed.UcvtfVector.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledFromFixed.UcvtfVector.Fields at v
  refine AccessExit.realCases (D := SimdScaledFromFixed.UcvtfVector.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledFromFixed.UcvtfVector.body R b v)
  unfold SimdScaledFromFixed.UcvtfVector.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledFromFixed

theorem AccessExit.scaledToFixed {W : Footprint} {x : State} (real : Type) [SailReal real] [SailReal.Laws real]
    (bti vector wide unsigned : Bool) (d n : Fin 32) (hi : BitVec 4) (lo : BitVec 3) :
    AccessExit W x (SimdScaledToFixed.converted real bti vector wide unsigned d n hi lo) := by
  have bad : AccessExit W x (SimdScaledToFixed.reject bti) := eodW bti AccessExit.undefined
  have width (fmt : Format) (f : SimdToFixed.Fraction fmt) :
      AccessExit W x (SimdScaledToFixed.byFormat real bti vector wide unsigned d n fmt f) := by
    apply SimdScaledToFixed.byFormat_property (AccessExit W x)
    · intro w g
      unfold SimdScaledToFixed.accepted
      apply eodW
      unfold SimdToFixed.scaledProgram
      apply simdToFixed
    · exact bad
  unfold SimdScaledToFixed.converted
  split
  · exact seeRaise _
  · split
    · exact bad
    · exact closed.test (width .half _) bad
    · exact width .single _
    · exact width .double _

private theorem accessFcvtzsScalar : AccessForm SimdScaledToFixed.FcvtzsScalar.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledToFixed.FcvtzsScalar.Fields at v
  refine AccessExit.realCases (D := SimdScaledToFixed.FcvtzsScalar.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledToFixed.FcvtzsScalar.body R b v)
  unfold SimdScaledToFixed.FcvtzsScalar.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledToFixed

private theorem accessFcvtzsVector : AccessForm SimdScaledToFixed.FcvtzsVector.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledToFixed.FcvtzsVector.Fields at v
  refine AccessExit.realCases (D := SimdScaledToFixed.FcvtzsVector.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledToFixed.FcvtzsVector.body R b v)
  unfold SimdScaledToFixed.FcvtzsVector.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledToFixed

private theorem accessFcvtzuScalar : AccessForm SimdScaledToFixed.FcvtzuScalar.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledToFixed.FcvtzuScalar.Fields at v
  refine AccessExit.realCases (D := SimdScaledToFixed.FcvtzuScalar.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledToFixed.FcvtzuScalar.body R b v)
  unfold SimdScaledToFixed.FcvtzuScalar.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledToFixed

private theorem accessFcvtzuVector : AccessForm SimdScaledToFixed.FcvtzuVector.witness := by
  intro W x hs hd cs hc R _ _ v
  change SimdScaledToFixed.FcvtzuVector.Fields at v
  refine AccessExit.realCases (D := SimdScaledToFixed.FcvtzuVector.body) (v := v) hd hs ?_ cs hc
  intro b
  change AccessExit W x (SimdScaledToFixed.FcvtzuVector.body R b v)
  unfold SimdScaledToFixed.FcvtzuVector.body
  rw [Case.ofLawful_prog]
  apply AccessExit.scaledToFixed

@[expose] noncomputable def formsSimdScaled : List Form :=
  [SimdScaledFromFixed.ScvtfScalar.form,
   SimdScaledFromFixed.ScvtfVector.form,
   SimdScaledFromFixed.UcvtfScalar.form,
   SimdScaledFromFixed.UcvtfVector.form,
   SimdScaledToFixed.FcvtzsScalar.form,
   SimdScaledToFixed.FcvtzsVector.form,
   SimdScaledToFixed.FcvtzuScalar.form,
   SimdScaledToFixed.FcvtzuVector.form]

theorem checkedSimdScaled : CheckedAccess formsSimdScaled := by
  refine CheckedAccess.cons (w := SimdScaledFromFixed.ScvtfScalar.witness) rfl accessScvtfScalar ?_
  refine CheckedAccess.cons (w := SimdScaledFromFixed.ScvtfVector.witness) rfl accessScvtfVector ?_
  refine CheckedAccess.cons (w := SimdScaledFromFixed.UcvtfScalar.witness) rfl accessUcvtfScalar ?_
  refine CheckedAccess.cons (w := SimdScaledFromFixed.UcvtfVector.witness) rfl accessUcvtfVector ?_
  refine CheckedAccess.cons (w := SimdScaledToFixed.FcvtzsScalar.witness) rfl accessFcvtzsScalar ?_
  refine CheckedAccess.cons (w := SimdScaledToFixed.FcvtzsVector.witness) rfl accessFcvtzsVector ?_
  refine CheckedAccess.cons (w := SimdScaledToFixed.FcvtzuScalar.witness) rfl accessFcvtzuScalar ?_
  refine CheckedAccess.cons (w := SimdScaledToFixed.FcvtzuVector.witness) rfl accessFcvtzuVector ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
