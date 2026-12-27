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

theorem checkedSaturating1 [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    (tr : TrapProjection) : CheckedAccess formsSaturating1 := by
  refine
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqsubVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqsubScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqsubVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqrshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SqshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SrshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SrshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.SshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqrshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqrshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UqshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UrshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UrshlVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.btiCons tr VectorArithmetic.UshlScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshlImmediateScalar.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshlImmediateVector.data rfl _ rfl ?_ <|
    IsaWitness.Release.Export.Access.CheckedAccess.eodCons VectorArithmetic.SqshluImmediateScalar.data rfl _ rfl ?_ <|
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
