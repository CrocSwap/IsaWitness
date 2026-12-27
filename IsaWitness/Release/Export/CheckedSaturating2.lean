/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SaturatingExit

open IsaWitness.Release.Export.Access (CheckedAccess TrapProjection)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.Memory.Lanes
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

set_option maxHeartbeats 2000000

theorem checkedSaturating2 [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    (tr : TrapProjection) : CheckedAccess formsSaturating2 := by
  refine
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshluImmediateVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.UqshlImmediateScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.UqshlImmediateVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmulhElementScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmulhElementVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrdmulhElementScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrdmulhElementVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqrdmlahElementScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqrdmlahElementVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqrdmlshElementScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqrdmlshElementVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmullScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmullVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlalScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlalVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlslScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlslVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmullIndexedScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmullIndexedVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlalIndexedScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqdmlalIndexedVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.nil
  all_goals
    intro W x
    first
    | (intro b a
       first
       | refine IsaWitness.Release.Export.Access.AccessExit.closed.bumps _ (IsaWitness.Release.Export.Access.AccessExit.eodW tr _ ?_)
       | refine IsaWitness.Release.Export.Access.AccessExit.eodW tr _ ?_
       | refine IsaWitness.Release.Export.Access.AccessExit.closed.test (IsaWitness.Release.Export.Access.AccessExit.closed.bumps _ (IsaWitness.Release.Export.Access.AccessExit.eodW tr _ ?_))
            (IsaWitness.Release.Export.Access.AccessExit.eodW tr _ IsaWitness.Release.Export.Access.AccessExit.undefined)
       | refine IsaWitness.Release.Export.Access.AccessExit.ite (IsaWitness.Release.Export.Access.AccessExit.raiseSee _) (IsaWitness.Release.Export.Access.AccessExit.eodW tr _ ?_))
    | intro a
    first
    | exact IsaWitness.Release.Export.Access.AccessExit.satGuarded tr _ _ _ _ _ _
    | exact AccessExit.featureWrap _ _ (AccessExit.satGuarded tr _ _ _ _ _) _
    | exact AccessExit.satProg tr _ _ _
end IsaWitness.Release.Export.Access
