/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.ArithmeticExit
public import IsaWitness.Std.Cycle.Proof.NegatedExit
public import IsaWitness.Std.Cycle.Proof.CompareExit
public import IsaWitness.Std.Cycle.Proof.MinMaxExit
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: specialize the verified decode cases at the actual inventory witnesses.
private theorem accessFcmp : AccessForm Fcmp.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fcmpCases (real := R) hd hs a cs hc

private theorem accessFcmpe : AccessForm Fcmpe.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fcmpeCases (real := R) hd hs a cs hc

private theorem accessFccmp : AccessForm Fccmp.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fccmpCases (real := R) hd hs a cs hc

private theorem accessFccmpe : AccessForm Fccmpe.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fccmpeCases (real := R) hd hs a cs hc

private theorem accessFabs : AccessForm Fabs.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fabsCases (real := R) hd hs a cs hc

private theorem accessFneg : AccessForm Fneg.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fnegCases (real := R) hd hs a cs hc

private theorem accessFmin : AccessForm MinMax.Fmin.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fminCases (real := R) hd hs a cs hc

private theorem accessFmax : AccessForm MinMax.Fmax.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fmaxCases (real := R) hd hs a cs hc

private theorem accessFminnm : AccessForm MinMax.Fminnm.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fminnmCases (real := R) hd hs a cs hc

private theorem accessFmaxnm : AccessForm MinMax.Fmaxnm.witness := by
  intro W x hs hd cs hc R _ _ a
  exact AccessExit.fmaxnmCases (real := R) hd hs a cs hc

@[expose] noncomputable def formsFpCompareSign : List Form :=
  [Fcmp.form, Fcmpe.form, Fccmp.form, Fccmpe.form, Fabs.form, Fneg.form, MinMax.Fmin.form, MinMax.Fmax.form, MinMax.Fminnm.form, MinMax.Fmaxnm.form]

theorem checkedFpCompareSign : CheckedAccess formsFpCompareSign := by
  refine CheckedAccess.cons (w := Fcmp.witness) rfl accessFcmp ?_
  refine CheckedAccess.cons (w := Fcmpe.witness) rfl accessFcmpe ?_
  refine CheckedAccess.cons (w := Fccmp.witness) rfl accessFccmp ?_
  refine CheckedAccess.cons (w := Fccmpe.witness) rfl accessFccmpe ?_
  refine CheckedAccess.cons (w := Fabs.witness) rfl accessFabs ?_
  refine CheckedAccess.cons (w := Fneg.witness) rfl accessFneg ?_
  refine CheckedAccess.cons (w := MinMax.Fmin.witness) rfl accessFmin ?_
  refine CheckedAccess.cons (w := MinMax.Fmax.witness) rfl accessFmax ?_
  refine CheckedAccess.cons (w := MinMax.Fminnm.witness) rfl accessFminnm ?_
  refine CheckedAccess.cons (w := MinMax.Fmaxnm.witness) rfl accessFmaxnm ?_
  exact CheckedAccess.nil

@[expose] noncomputable def formsFpScalar : List Form :=
  formsFpArithmetic ++ formsFpNegPrecision ++ formsFpCompareSign

theorem checkedFpScalar : CheckedAccess formsFpScalar :=
  CheckedAccess.append (CheckedAccess.append checkedFpArithmetic checkedFpNegPrecision) checkedFpCompareSign

end
end IsaWitness.Std.Cycle.Proof

