/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.FpOnlyWidth
public import IsaWitness.Std.Forms.ScalarFP.SimdWidenFPForm
public import IsaWitness.Std.Forms.ScalarFP.SimdNarrowFPForm
public import IsaWitness.Std.Forms.ScalarFP.SimdOddNarrowForms
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: the size rejection branch precedes all lane effects.
private theorem accessFcvtl : AccessForm Fcvtl.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fcvtl.body) hd hs _ cs hc
  intro b
  unfold Fcvtl.body
  erw [Case.ofLawful_prog]
  apply AccessExit.eodW
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  apply widen_body

private theorem accessFcvtn : AccessForm Fcvtn.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fcvtn.body) hd hs _ cs hc
  intro b
  unfold Fcvtn.body
  erw [Case.ofLawful_prog]
  apply AccessExit.eodW
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  apply narrow_body

private theorem accessFcvtxnScalar : AccessForm FcvtxnScalar.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := FcvtxnScalar.body) hd hs _ cs hc
  intro b
  unfold FcvtxnScalar.body
  erw [Case.ofLawful_prog]
  unfold FcvtxnScalar.tail
  split
  · exact AccessExit.eodW b AccessExit.undefined
  apply AccessExit.eodW
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  apply odd_body

private theorem accessFcvtxnVector : AccessForm FcvtxnVector.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := FcvtxnVector.body) hd hs _ cs hc
  intro b
  unfold FcvtxnVector.body
  erw [Case.ofLawful_prog]
  unfold FcvtxnVector.tail
  split
  · exact AccessExit.eodW b AccessExit.undefined
  apply AccessExit.eodW
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  apply odd_body

@[expose] noncomputable def formsFpWidth : List Form :=
  [Fcvtl.form, Fcvtn.form, FcvtxnScalar.form, FcvtxnVector.form]

theorem checkedFpWidth : CheckedAccess formsFpWidth := by
  refine CheckedAccess.cons (w := Fcvtl.witness) rfl accessFcvtl ?_
  refine CheckedAccess.cons (w := Fcvtn.witness) rfl accessFcvtn ?_
  refine CheckedAccess.cons (w := FcvtxnScalar.witness) rfl accessFcvtxnScalar ?_
  refine CheckedAccess.cons (w := FcvtxnVector.witness) rfl accessFcvtxnVector ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof

