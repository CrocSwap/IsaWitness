/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CheckedGprFpBase
public import IsaWitness.Release.Export.L6CheckedGprFpRound
public import IsaWitness.Release.Export.L6CheckedGprFpScaled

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

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [FpEntry]

def formsGprFp : List Form :=
  formsGprFpBase ++ formsGprFpRound ++ formsGprFpScaled

theorem checkedGprFp [RestoreComposeMono.Facts] (tr : TrapProjection) :
    CheckedAccess formsGprFp :=
  (((checkedGprFpBase tr).append (checkedGprFpRound tr)).append (checkedGprFpScaled tr))

end IsaWitness.Release.Export.L6Access
