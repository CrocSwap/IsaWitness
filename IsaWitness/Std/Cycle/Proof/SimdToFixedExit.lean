/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SimdFixedExit
public import IsaWitness.Std.Cycle.Proof.FaultCase387
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Forms.ScalarFP.SignValue.Defs
import all IsaWitness.Std.Forms.ScalarFP.SimdFromFixed
import all IsaWitness.Std.Forms.ScalarFP.SimdToFixed
public import IsaWitness.Std.Forms.ScalarFP.SimdToFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms
import all IsaWitness.Std.Forms.ScalarFP.SimdToFixedForms
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


-- Each tail selects a geometry, checks FP16 support or rejects an invalid vector width.
local macro "fixedForm" fields:ident body:ident tail:ident valid:ident : tactic =>
  `(tactic| (
    intro W x hs hd cs hc R _ _ v
    change $fields at v
    refine AccessExit.realCases (D := $body) (v := v) hd hs ?_ cs hc
    intro b
    change AccessExit W x ($body R b v)
    unfold $body
    rw [Case.ofLawful_prog]
    have good {fmt : Format} {w : Nat} (g : SimdToFixed.Geometry fmt w) :
        AccessExit W x ($valid R b g v) := by
      unfold $valid
      apply AccessExit.eodW
      first | unfold SimdToFixed.program | unfold SimdToFixed.bulkProgram
      apply AccessExit.simdToFixed
    unfold $tail
    repeat' first
      | split
      | apply good
      | exact AccessExit.eodW b AccessExit.undefined
      | apply AccessExit.closed.test))

private theorem accessFcvtasHalfScalar : AccessForm FcvtasHalfScalar.witness := by
  fixedForm FcvtasHalfScalar.Fields FcvtasHalfScalar.body FcvtasHalfScalar.tail FcvtasHalfScalar.valid

private theorem accessFcvtasFullScalar : AccessForm FcvtasFullScalar.witness := by
  fixedForm FcvtasFullScalar.Fields FcvtasFullScalar.body FcvtasFullScalar.tail FcvtasFullScalar.valid

private theorem accessFcvtasHalfVector : AccessForm FcvtasHalfVector.witness := by
  fixedForm FcvtasHalfVector.Fields FcvtasHalfVector.body FcvtasHalfVector.tail FcvtasHalfVector.valid

private theorem accessFcvtasFullVector : AccessForm FcvtasFullVector.witness := by
  fixedForm FcvtasFullVector.Fields FcvtasFullVector.body FcvtasFullVector.tail FcvtasFullVector.valid

private theorem accessFcvtauHalfScalar : AccessForm FcvtauHalfScalar.witness := by
  fixedForm FcvtauHalfScalar.Fields FcvtauHalfScalar.body FcvtauHalfScalar.tail FcvtauHalfScalar.valid

private theorem accessFcvtauFullScalar : AccessForm FcvtauFullScalar.witness := by
  fixedForm FcvtauFullScalar.Fields FcvtauFullScalar.body FcvtauFullScalar.tail FcvtauFullScalar.valid

private theorem accessFcvtauHalfVector : AccessForm FcvtauHalfVector.witness := by
  fixedForm FcvtauHalfVector.Fields FcvtauHalfVector.body FcvtauHalfVector.tail FcvtauHalfVector.valid

private theorem accessFcvtauFullVector : AccessForm FcvtauFullVector.witness := by
  fixedForm FcvtauFullVector.Fields FcvtauFullVector.body FcvtauFullVector.tail FcvtauFullVector.valid

private theorem accessFcvtmsHalfScalar : AccessForm FcvtmsHalfScalar.witness := by
  fixedForm FcvtmsHalfScalar.Fields FcvtmsHalfScalar.body FcvtmsHalfScalar.tail FcvtmsHalfScalar.valid

private theorem accessFcvtmsFullScalar : AccessForm FcvtmsFullScalar.witness := by
  fixedForm FcvtmsFullScalar.Fields FcvtmsFullScalar.body FcvtmsFullScalar.tail FcvtmsFullScalar.valid

private theorem accessFcvtmsHalfVector : AccessForm FcvtmsHalfVector.witness := by
  fixedForm FcvtmsHalfVector.Fields FcvtmsHalfVector.body FcvtmsHalfVector.tail FcvtmsHalfVector.valid

private theorem accessFcvtmsFullVector : AccessForm FcvtmsFullVector.witness := by
  fixedForm FcvtmsFullVector.Fields FcvtmsFullVector.body FcvtmsFullVector.tail FcvtmsFullVector.valid

private theorem accessFcvtmuHalfScalar : AccessForm FcvtmuHalfScalar.witness := by
  fixedForm FcvtmuHalfScalar.Fields FcvtmuHalfScalar.body FcvtmuHalfScalar.tail FcvtmuHalfScalar.valid

private theorem accessFcvtmuFullScalar : AccessForm FcvtmuFullScalar.witness := by
  fixedForm FcvtmuFullScalar.Fields FcvtmuFullScalar.body FcvtmuFullScalar.tail FcvtmuFullScalar.valid

private theorem accessFcvtmuHalfVector : AccessForm FcvtmuHalfVector.witness := by
  fixedForm FcvtmuHalfVector.Fields FcvtmuHalfVector.body FcvtmuHalfVector.tail FcvtmuHalfVector.valid

private theorem accessFcvtmuFullVector : AccessForm FcvtmuFullVector.witness := by
  fixedForm FcvtmuFullVector.Fields FcvtmuFullVector.body FcvtmuFullVector.tail FcvtmuFullVector.valid

private theorem accessFcvtnsHalfScalar : AccessForm FcvtnsHalfScalar.witness := by
  fixedForm FcvtnsHalfScalar.Fields FcvtnsHalfScalar.body FcvtnsHalfScalar.tail FcvtnsHalfScalar.valid

private theorem accessFcvtnsFullScalar : AccessForm FcvtnsFullScalar.witness := by
  fixedForm FcvtnsFullScalar.Fields FcvtnsFullScalar.body FcvtnsFullScalar.tail FcvtnsFullScalar.valid

private theorem accessFcvtnsHalfVector : AccessForm FcvtnsHalfVector.witness := by
  fixedForm FcvtnsHalfVector.Fields FcvtnsHalfVector.body FcvtnsHalfVector.tail FcvtnsHalfVector.valid

private theorem accessFcvtnsFullVector : AccessForm FcvtnsFullVector.witness := by
  fixedForm FcvtnsFullVector.Fields FcvtnsFullVector.body FcvtnsFullVector.tail FcvtnsFullVector.valid

private theorem accessFcvtnuHalfScalar : AccessForm FcvtnuHalfScalar.witness := by
  fixedForm FcvtnuHalfScalar.Fields FcvtnuHalfScalar.body FcvtnuHalfScalar.tail FcvtnuHalfScalar.valid

private theorem accessFcvtnuFullScalar : AccessForm FcvtnuFullScalar.witness := by
  fixedForm FcvtnuFullScalar.Fields FcvtnuFullScalar.body FcvtnuFullScalar.tail FcvtnuFullScalar.valid

private theorem accessFcvtnuHalfVector : AccessForm FcvtnuHalfVector.witness := by
  fixedForm FcvtnuHalfVector.Fields FcvtnuHalfVector.body FcvtnuHalfVector.tail FcvtnuHalfVector.valid

private theorem accessFcvtnuFullVector : AccessForm FcvtnuFullVector.witness := by
  fixedForm FcvtnuFullVector.Fields FcvtnuFullVector.body FcvtnuFullVector.tail FcvtnuFullVector.valid

private theorem accessFcvtpsHalfScalar : AccessForm FcvtpsHalfScalar.witness := by
  fixedForm FcvtpsHalfScalar.Fields FcvtpsHalfScalar.body FcvtpsHalfScalar.tail FcvtpsHalfScalar.valid

private theorem accessFcvtpsFullScalar : AccessForm FcvtpsFullScalar.witness := by
  fixedForm FcvtpsFullScalar.Fields FcvtpsFullScalar.body FcvtpsFullScalar.tail FcvtpsFullScalar.valid

private theorem accessFcvtpsHalfVector : AccessForm FcvtpsHalfVector.witness := by
  fixedForm FcvtpsHalfVector.Fields FcvtpsHalfVector.body FcvtpsHalfVector.tail FcvtpsHalfVector.valid

private theorem accessFcvtpsFullVector : AccessForm FcvtpsFullVector.witness := by
  fixedForm FcvtpsFullVector.Fields FcvtpsFullVector.body FcvtpsFullVector.tail FcvtpsFullVector.valid

private theorem accessFcvtpuHalfScalar : AccessForm FcvtpuHalfScalar.witness := by
  fixedForm FcvtpuHalfScalar.Fields FcvtpuHalfScalar.body FcvtpuHalfScalar.tail FcvtpuHalfScalar.valid

private theorem accessFcvtpuFullScalar : AccessForm FcvtpuFullScalar.witness := by
  fixedForm FcvtpuFullScalar.Fields FcvtpuFullScalar.body FcvtpuFullScalar.tail FcvtpuFullScalar.valid

private theorem accessFcvtpuHalfVector : AccessForm FcvtpuHalfVector.witness := by
  fixedForm FcvtpuHalfVector.Fields FcvtpuHalfVector.body FcvtpuHalfVector.tail FcvtpuHalfVector.valid

private theorem accessFcvtpuFullVector : AccessForm FcvtpuFullVector.witness := by
  fixedForm FcvtpuFullVector.Fields FcvtpuFullVector.body FcvtpuFullVector.tail FcvtpuFullVector.valid

private theorem accessFcvtzsHalfScalar : AccessForm FcvtzsHalfScalar.witness := by
  fixedForm FcvtzsHalfScalar.Fields FcvtzsHalfScalar.body FcvtzsHalfScalar.tail FcvtzsHalfScalar.valid

private theorem accessFcvtzsFullScalar : AccessForm FcvtzsFullScalar.witness := by
  fixedForm FcvtzsFullScalar.Fields FcvtzsFullScalar.body FcvtzsFullScalar.tail FcvtzsFullScalar.valid

private theorem accessFcvtzsHalfVector : AccessForm FcvtzsHalfVector.witness := by
  fixedForm FcvtzsHalfVector.Fields FcvtzsHalfVector.body FcvtzsHalfVector.tail FcvtzsHalfVector.valid

private theorem accessFcvtzsFullVector : AccessForm FcvtzsFullVector.witness := by
  fixedForm FcvtzsFullVector.Fields FcvtzsFullVector.body FcvtzsFullVector.tail FcvtzsFullVector.valid

private theorem accessFcvtzuHalfScalar : AccessForm FcvtzuHalfScalar.witness := by
  fixedForm FcvtzuHalfScalar.Fields FcvtzuHalfScalar.body FcvtzuHalfScalar.tail FcvtzuHalfScalar.valid

private theorem accessFcvtzuFullScalar : AccessForm FcvtzuFullScalar.witness := by
  fixedForm FcvtzuFullScalar.Fields FcvtzuFullScalar.body FcvtzuFullScalar.tail FcvtzuFullScalar.valid

private theorem accessFcvtzuHalfVector : AccessForm FcvtzuHalfVector.witness := by
  fixedForm FcvtzuHalfVector.Fields FcvtzuHalfVector.body FcvtzuHalfVector.tail FcvtzuHalfVector.valid

private theorem accessFcvtzuFullVector : AccessForm FcvtzuFullVector.witness := by
  fixedForm FcvtzuFullVector.Fields FcvtzuFullVector.body FcvtzuFullVector.tail FcvtzuFullVector.valid


@[expose] noncomputable def formsSimdToFixed : List Form :=
  [FcvtasHalfScalar.form,
   FcvtasFullScalar.form,
   FcvtasHalfVector.form,
   FcvtasFullVector.form,
   FcvtauHalfScalar.form,
   FcvtauFullScalar.form,
   FcvtauHalfVector.form,
   FcvtauFullVector.form,
   FcvtmsHalfScalar.form,
   FcvtmsFullScalar.form,
   FcvtmsHalfVector.form,
   FcvtmsFullVector.form,
   FcvtmuHalfScalar.form,
   FcvtmuFullScalar.form,
   FcvtmuHalfVector.form,
   FcvtmuFullVector.form,
   FcvtnsHalfScalar.form,
   FcvtnsFullScalar.form,
   FcvtnsHalfVector.form,
   FcvtnsFullVector.form,
   FcvtnuHalfScalar.form,
   FcvtnuFullScalar.form,
   FcvtnuHalfVector.form,
   FcvtnuFullVector.form,
   FcvtpsHalfScalar.form,
   FcvtpsFullScalar.form,
   FcvtpsHalfVector.form,
   FcvtpsFullVector.form,
   FcvtpuHalfScalar.form,
   FcvtpuFullScalar.form,
   FcvtpuHalfVector.form,
   FcvtpuFullVector.form,
   FcvtzsHalfScalar.form,
   FcvtzsFullScalar.form,
   FcvtzsHalfVector.form,
   FcvtzsFullVector.form,
   FcvtzuHalfScalar.form,
   FcvtzuFullScalar.form,
   FcvtzuHalfVector.form,
   FcvtzuFullVector.form]

theorem checkedSimdToFixed : CheckedAccess formsSimdToFixed := by
  refine CheckedAccess.cons (w := FcvtasHalfScalar.witness) rfl accessFcvtasHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtasFullScalar.witness) rfl accessFcvtasFullScalar ?_
  refine CheckedAccess.cons (w := FcvtasHalfVector.witness) rfl accessFcvtasHalfVector ?_
  refine CheckedAccess.cons (w := FcvtasFullVector.witness) rfl accessFcvtasFullVector ?_
  refine CheckedAccess.cons (w := FcvtauHalfScalar.witness) rfl accessFcvtauHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtauFullScalar.witness) rfl accessFcvtauFullScalar ?_
  refine CheckedAccess.cons (w := FcvtauHalfVector.witness) rfl accessFcvtauHalfVector ?_
  refine CheckedAccess.cons (w := FcvtauFullVector.witness) rfl accessFcvtauFullVector ?_
  refine CheckedAccess.cons (w := FcvtmsHalfScalar.witness) rfl accessFcvtmsHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtmsFullScalar.witness) rfl accessFcvtmsFullScalar ?_
  refine CheckedAccess.cons (w := FcvtmsHalfVector.witness) rfl accessFcvtmsHalfVector ?_
  refine CheckedAccess.cons (w := FcvtmsFullVector.witness) rfl accessFcvtmsFullVector ?_
  refine CheckedAccess.cons (w := FcvtmuHalfScalar.witness) rfl accessFcvtmuHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtmuFullScalar.witness) rfl accessFcvtmuFullScalar ?_
  refine CheckedAccess.cons (w := FcvtmuHalfVector.witness) rfl accessFcvtmuHalfVector ?_
  refine CheckedAccess.cons (w := FcvtmuFullVector.witness) rfl accessFcvtmuFullVector ?_
  refine CheckedAccess.cons (w := FcvtnsHalfScalar.witness) rfl accessFcvtnsHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtnsFullScalar.witness) rfl accessFcvtnsFullScalar ?_
  refine CheckedAccess.cons (w := FcvtnsHalfVector.witness) rfl accessFcvtnsHalfVector ?_
  refine CheckedAccess.cons (w := FcvtnsFullVector.witness) rfl accessFcvtnsFullVector ?_
  refine CheckedAccess.cons (w := FcvtnuHalfScalar.witness) rfl accessFcvtnuHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtnuFullScalar.witness) rfl accessFcvtnuFullScalar ?_
  refine CheckedAccess.cons (w := FcvtnuHalfVector.witness) rfl accessFcvtnuHalfVector ?_
  refine CheckedAccess.cons (w := FcvtnuFullVector.witness) rfl accessFcvtnuFullVector ?_
  refine CheckedAccess.cons (w := FcvtpsHalfScalar.witness) rfl accessFcvtpsHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtpsFullScalar.witness) rfl accessFcvtpsFullScalar ?_
  refine CheckedAccess.cons (w := FcvtpsHalfVector.witness) rfl accessFcvtpsHalfVector ?_
  refine CheckedAccess.cons (w := FcvtpsFullVector.witness) rfl accessFcvtpsFullVector ?_
  refine CheckedAccess.cons (w := FcvtpuHalfScalar.witness) rfl accessFcvtpuHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtpuFullScalar.witness) rfl accessFcvtpuFullScalar ?_
  refine CheckedAccess.cons (w := FcvtpuHalfVector.witness) rfl accessFcvtpuHalfVector ?_
  refine CheckedAccess.cons (w := FcvtpuFullVector.witness) rfl accessFcvtpuFullVector ?_
  refine CheckedAccess.cons (w := FcvtzsHalfScalar.witness) rfl accessFcvtzsHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtzsFullScalar.witness) rfl accessFcvtzsFullScalar ?_
  refine CheckedAccess.cons (w := FcvtzsHalfVector.witness) rfl accessFcvtzsHalfVector ?_
  refine CheckedAccess.cons (w := FcvtzsFullVector.witness) rfl accessFcvtzsFullVector ?_
  refine CheckedAccess.cons (w := FcvtzuHalfScalar.witness) rfl accessFcvtzuHalfScalar ?_
  refine CheckedAccess.cons (w := FcvtzuFullScalar.witness) rfl accessFcvtzuFullScalar ?_
  refine CheckedAccess.cons (w := FcvtzuHalfVector.witness) rfl accessFcvtzuHalfVector ?_
  refine CheckedAccess.cons (w := FcvtzuFullVector.witness) rfl accessFcvtzuFullVector ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
