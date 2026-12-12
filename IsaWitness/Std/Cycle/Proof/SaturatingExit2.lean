/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SaturatingExitKit
public import IsaWitness.Std.Cycle.Proof.MoveExit
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingImmediateForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingIndexedHighForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingLongForms
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep

/-! # SaturatingExit, part 2: saturating vector forms are `AccessExit` -/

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

private theorem accessSat2_0 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateVector.witness := by
  sat_access

private theorem accessSat2_1 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.witness := by
  sat_access

private theorem accessSat2_2 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateVector.witness := by
  sat_access

private theorem accessSat2_3 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementScalar.witness := by
  sat_access

private theorem accessSat2_4 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementVector.witness := by
  sat_access

private theorem accessSat2_5 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementScalar.witness := by
  sat_access

private theorem accessSat2_6 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementVector.witness := by
  sat_access

private theorem accessSat2_7 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementScalar.witness := by
  sat_access

private theorem accessSat2_8 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementVector.witness := by
  sat_access

private theorem accessSat2_9 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementScalar.witness := by
  sat_access

private theorem accessSat2_10 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementVector.witness := by
  sat_access

private theorem accessSat2_11 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmullScalar.witness := by
  sat_access

private theorem accessSat2_12 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmullVector.witness := by
  sat_access

private theorem accessSat2_13 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlalScalar.witness := by
  sat_access

private theorem accessSat2_14 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlalVector.witness := by
  sat_access

private theorem accessSat2_15 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlslScalar.witness := by
  sat_access

private theorem accessSat2_16 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlslVector.witness := by
  sat_access

private theorem accessSat2_17 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedScalar.witness := by
  sat_access

private theorem accessSat2_18 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedVector.witness := by
  sat_access

private theorem accessSat2_19 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedScalar.witness := by
  sat_access

private theorem accessSat2_20 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedVector.witness := by
  sat_access

@[expose] noncomputable def formsSaturating2 : List Form :=
  [IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmullScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmullVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlalScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlalVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlslScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlslVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedVector.form]

theorem checkedSaturating2 : CheckedAccess formsSaturating2 := by
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateVector.witness) rfl accessSat2_0 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.witness) rfl accessSat2_1 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateVector.witness) rfl accessSat2_2 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementScalar.witness) rfl accessSat2_3 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementVector.witness) rfl accessSat2_4 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementScalar.witness) rfl accessSat2_5 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementVector.witness) rfl accessSat2_6 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementScalar.witness) rfl accessSat2_7 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementVector.witness) rfl accessSat2_8 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementScalar.witness) rfl accessSat2_9 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementVector.witness) rfl accessSat2_10 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmullScalar.witness) rfl accessSat2_11 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmullVector.witness) rfl accessSat2_12 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlalScalar.witness) rfl accessSat2_13 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlalVector.witness) rfl accessSat2_14 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlslScalar.witness) rfl accessSat2_15 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlslVector.witness) rfl accessSat2_16 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedScalar.witness) rfl accessSat2_17 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedVector.witness) rfl accessSat2_18 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedScalar.witness) rfl accessSat2_19 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedVector.witness) rfl accessSat2_20 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
