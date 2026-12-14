/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SaturatingExit

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Release.Export.L6Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.L6.L5B

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.L6.L5A
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]




set_option maxHeartbeats 2000000

theorem checkedSaturating2 [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    (tr : TrapProjection) : CheckedAccess formsSaturating2 := by
  refine
    CheckedAccess.eodCons VectorArithmetic.SqshluImmediateVector.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.UqshlImmediateScalar.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.UqshlImmediateVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmulhElementScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmulhElementVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqrdmulhElementScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqrdmulhElementVector.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.SqrdmlahElementScalar.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.SqrdmlahElementVector.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.SqrdmlshElementScalar.data rfl _ rfl ?_ <|
    CheckedAccess.eodCons VectorArithmetic.SqrdmlshElementVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmullScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmullVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlalScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlalVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlslScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlslVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmullIndexedScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmullIndexedVector.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlalIndexedScalar.data rfl _ rfl ?_ <|
    CheckedAccess.btiCons tr VectorArithmetic.SqdmlalIndexedVector.data rfl _ rfl ?_ <|
    CheckedAccess.nil
  all_goals
    intro W x
    first
    | (intro b a
       first
       | refine AccessExit.closed.bumps _ (AccessExit.eodW tr _ ?_)
       | refine AccessExit.eodW tr _ ?_
       | refine AccessExit.closed.test (AccessExit.closed.bumps _ (AccessExit.eodW tr _ ?_))
            (AccessExit.eodW tr _ AccessExit.undefined)
       | refine AccessExit.ite (AccessExit.raiseSee _) (AccessExit.eodW tr _ ?_))
    | intro a
    first
    | exact AccessExit.satGuarded tr _ _ _ _ _ _
    | exact AccessExit.featureWrap _ _ (AccessExit.satGuarded tr _ _ _ _ _) _
    | exact AccessExit.satProg tr _ _ _
end IsaWitness.Release.Export.L6Access
