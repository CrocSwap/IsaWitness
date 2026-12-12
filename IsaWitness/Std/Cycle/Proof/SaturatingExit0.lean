/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SaturatingExitKit
public import IsaWitness.Std.Cycle.Proof.MoveExit
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.MulHigh
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.MulHighAcc
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatAdd
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatMixedAdd
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatNegAbs
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatSub
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep

/-! # SaturatingExit, part 0: saturating vector forms are `AccessExit` -/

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

private theorem accessSat0_0 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahScalar.witness := by
  sat_access

private theorem accessSat0_1 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahVector.witness := by
  sat_access

private theorem accessSat0_2 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshScalar.witness := by
  sat_access

private theorem accessSat0_3 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshVector.witness := by
  sat_access

private theorem accessSat0_4 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmulhScalar.witness := by
  sat_access

private theorem accessSat0_5 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqdmulhVector.witness := by
  sat_access

private theorem accessSat0_6 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhScalar.witness := by
  sat_access

private theorem accessSat0_7 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhVector.witness := by
  sat_access

private theorem accessSat0_8 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqaddScalar.witness := by
  sat_access

private theorem accessSat0_9 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqaddVector.witness := by
  sat_access

private theorem accessSat0_10 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqaddScalar.witness := by
  sat_access

private theorem accessSat0_11 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UqaddVector.witness := by
  sat_access

private theorem accessSat0_12 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SuqaddScalar.witness := by
  sat_access

private theorem accessSat0_13 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SuqaddVector.witness := by
  sat_access

private theorem accessSat0_14 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.witness := by
  sat_access

private theorem accessSat0_15 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.witness := by
  sat_access

private theorem accessSat0_16 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqabsScalar.witness := by
  sat_access

private theorem accessSat0_17 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqabsVector.witness := by
  sat_access

private theorem accessSat0_18 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqnegScalar.witness := by
  sat_access

private theorem accessSat0_19 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqnegVector.witness := by
  sat_access

private theorem accessSat0_20 : AccessForm IsaWitness.Std.Forms.VectorArithmetic.SqsubScalar.witness := by
  sat_access

@[expose] noncomputable def formsSaturating0 : List Form :=
  [IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmulhScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqdmulhVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqaddScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqaddVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqaddScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UqaddVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SuqaddScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SuqaddVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqabsScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqabsVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqnegScalar.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqnegVector.form,
   IsaWitness.Std.Forms.VectorArithmetic.SqsubScalar.form]

theorem checkedSaturating0 : CheckedAccess formsSaturating0 := by
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahScalar.witness) rfl accessSat0_0 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahVector.witness) rfl accessSat0_1 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshScalar.witness) rfl accessSat0_2 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshVector.witness) rfl accessSat0_3 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmulhScalar.witness) rfl accessSat0_4 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqdmulhVector.witness) rfl accessSat0_5 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhScalar.witness) rfl accessSat0_6 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhVector.witness) rfl accessSat0_7 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqaddScalar.witness) rfl accessSat0_8 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqaddVector.witness) rfl accessSat0_9 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqaddScalar.witness) rfl accessSat0_10 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UqaddVector.witness) rfl accessSat0_11 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SuqaddScalar.witness) rfl accessSat0_12 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SuqaddVector.witness) rfl accessSat0_13 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.witness) rfl accessSat0_14 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.witness) rfl accessSat0_15 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqabsScalar.witness) rfl accessSat0_16 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqabsVector.witness) rfl accessSat0_17 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqnegScalar.witness) rfl accessSat0_18 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqnegVector.witness) rfl accessSat0_19 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.VectorArithmetic.SqsubScalar.witness) rfl accessSat0_20 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
