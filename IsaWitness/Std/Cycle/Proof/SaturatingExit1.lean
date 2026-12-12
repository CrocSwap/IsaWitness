/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SaturatingExitKit
public import IsaWitness.Std.Cycle.Proof.MoveExit
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatSub
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSqrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSqshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUqrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUqshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingImmediateForms
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep

/-! # SaturatingExit, part 1: saturating vector forms are `AccessExit` -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

local macro "sat_exec" : tactic => `(tactic|
  first
    | exact AccessExit.satGuarded _ _ _ _ _ _
    | exact AccessExit.featureWrap _ _ (AccessExit.satGuarded _ _ _ _ _) _
    | exact AccessExit.satExec _ _ _ _ _)

local macro "sat_access" : tactic => `(tactic|
  first
    | (intro W x hs hd
       refine AccessExit.btiCases _ _ _ hd hs (fun a => ?_)
       sat_exec)
    | (intro W x hs hd cs hc R _ _ a
       refine AccessExit.eodCases hd hs (fun b => ?_) cs hc
       first
         | (refine AccessExit.closed.bumps _ (AccessExit.eodW _ ?_); sat_exec)
         | (refine AccessExit.eodW _ ?_; sat_exec)
         | (refine AccessExit.closed.test (AccessExit.closed.bumps _ (AccessExit.eodW _ ?_))
              (AccessExit.eodW _ AccessExit.undefined); sat_exec)
         | (refine AccessExit.ite (AccessExit.raiseSee _) (AccessExit.eodW _ ?_); sat_exec)))

private theorem accessSat1_0 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqsubVector.witness := by
  sat_access

private theorem accessSat1_1 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqsubScalar.witness := by
  sat_access

private theorem accessSat1_2 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqsubVector.witness := by
  sat_access

private theorem accessSat1_3 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshlScalar.witness := by
  sat_access

private theorem accessSat1_4 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshlVector.witness := by
  sat_access

private theorem accessSat1_5 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshlScalar.witness := by
  sat_access

private theorem accessSat1_6 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshlVector.witness := by
  sat_access

private theorem accessSat1_7 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SrshlScalar.witness := by
  sat_access

private theorem accessSat1_8 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SrshlVector.witness := by
  sat_access

private theorem accessSat1_9 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SshlScalar.witness := by
  sat_access

private theorem accessSat1_10 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SshlVector.witness := by
  sat_access

private theorem accessSat1_11 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness := by
  sat_access

private theorem accessSat1_12 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqrshlVector.witness := by
  sat_access

private theorem accessSat1_13 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshlScalar.witness := by
  sat_access

private theorem accessSat1_14 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshlVector.witness := by
  sat_access

private theorem accessSat1_15 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UrshlScalar.witness := by
  sat_access

private theorem accessSat1_16 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UrshlVector.witness := by
  sat_access

private theorem accessSat1_17 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UshlScalar.witness := by
  sat_access

private theorem accessSat1_18 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateScalar.witness := by
  sat_access

private theorem accessSat1_19 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateVector.witness := by
  sat_access

private theorem accessSat1_20 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateScalar.witness := by
  sat_access

@[expose] noncomputable def formsSaturating1 : List Form :=
  [IsaWitness.Std.Forms.VectorArithmetic.SqsubVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqsubScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqsubVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SrshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SrshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqrshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UrshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UrshlVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UshlScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateScalar.form]

theorem checkedSaturating1 : CheckedAccess formsSaturating1 := by
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqsubVector.witness) rfl accessSat1_0 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqsubScalar.witness) rfl accessSat1_1 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqsubVector.witness) rfl accessSat1_2 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshlScalar.witness) rfl accessSat1_3 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshlVector.witness) rfl accessSat1_4 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshlScalar.witness) rfl accessSat1_5 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshlVector.witness) rfl accessSat1_6 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SrshlScalar.witness) rfl accessSat1_7 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SrshlVector.witness) rfl accessSat1_8 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SshlScalar.witness) rfl accessSat1_9 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SshlVector.witness) rfl accessSat1_10 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness) rfl accessSat1_11 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqrshlVector.witness) rfl accessSat1_12 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshlScalar.witness) rfl accessSat1_13 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshlVector.witness) rfl accessSat1_14 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UrshlScalar.witness) rfl accessSat1_15 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UrshlVector.witness) rfl accessSat1_16 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UshlScalar.witness) rfl accessSat1_17 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateScalar.witness) rfl accessSat1_18 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateVector.witness) rfl accessSat1_19 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateScalar.witness) rfl accessSat1_20 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
