/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SaturatingExitKit
public import IsaWitness.Std.Cycle.Proof.MoveExit
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingLongForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqrshrnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqrshrnVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqrshrunScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqrshrunVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqshrnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqshrnVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqshrunScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqshrunVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqxtnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqxtnVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqxtunScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.SqxtunVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqrshrnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqrshrnVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqshrnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqshrnVector
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqxtnScalar
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms.UqxtnVector
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep

/-! # SaturatingExit, part 3: saturating vector forms are `AccessExit` -/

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

private theorem accessSat3_0 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedScalar.witness := by
  sat_access

private theorem accessSat3_1 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedVector.witness := by
  sat_access

private theorem accessSat3_2 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshrnScalar.witness := by
  sat_access

private theorem accessSat3_3 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshrnVector.witness := by
  sat_access

private theorem accessSat3_4 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.witness := by
  sat_access

private theorem accessSat3_5 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrshrunVector.witness := by
  sat_access

private theorem accessSat3_6 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshrnScalar.witness := by
  sat_access

private theorem accessSat3_7 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshrnVector.witness := by
  sat_access

private theorem accessSat3_8 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshrunScalar.witness := by
  sat_access

private theorem accessSat3_9 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqshrunVector.witness := by
  sat_access

private theorem accessSat3_10 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqxtnScalar.witness := by
  sat_access

private theorem accessSat3_11 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqxtnVector.witness := by
  sat_access

private theorem accessSat3_12 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqxtunScalar.witness := by
  sat_access

private theorem accessSat3_13 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.witness := by
  sat_access

private theorem accessSat3_14 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqrshrnScalar.witness := by
  sat_access

private theorem accessSat3_15 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqrshrnVector.witness := by
  sat_access

private theorem accessSat3_16 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshrnScalar.witness := by
  sat_access

private theorem accessSat3_17 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqshrnVector.witness := by
  sat_access

private theorem accessSat3_18 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.witness := by
  sat_access

private theorem accessSat3_19 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqxtnVector.witness := by
  sat_access

@[expose] noncomputable def formsSaturating3 : List Form :=
  [IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshrnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshrnVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrshrunVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshrnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshrnVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshrunScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqshrunVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqxtnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqxtnVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqxtunScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqrshrnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqrshrnVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshrnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqshrnVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqxtnVector.form]

theorem checkedSaturating3 : CheckedAccess formsSaturating3 := by
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedScalar.witness) rfl accessSat3_0 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedVector.witness) rfl accessSat3_1 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshrnScalar.witness) rfl accessSat3_2 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshrnVector.witness) rfl accessSat3_3 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.witness) rfl accessSat3_4 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrshrunVector.witness) rfl accessSat3_5 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshrnScalar.witness) rfl accessSat3_6 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshrnVector.witness) rfl accessSat3_7 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshrunScalar.witness) rfl accessSat3_8 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqshrunVector.witness) rfl accessSat3_9 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqxtnScalar.witness) rfl accessSat3_10 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqxtnVector.witness) rfl accessSat3_11 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqxtunScalar.witness) rfl accessSat3_12 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.witness) rfl accessSat3_13 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqrshrnScalar.witness) rfl accessSat3_14 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqrshrnVector.witness) rfl accessSat3_15 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshrnScalar.witness) rfl accessSat3_16 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqshrnVector.witness) rfl accessSat3_17 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.witness) rfl accessSat3_18 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqxtnVector.witness) rfl accessSat3_19 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
