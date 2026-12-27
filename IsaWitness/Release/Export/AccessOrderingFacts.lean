/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.AccessOrdering
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.FaultCasesFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.UserExceptionProjections
public import IsaWitness.Release.Export.Proof.Syndrome.SvcFlatRead

/-! # User L2 (M9) Lift FP exit projections through control, access and decode wrappers. -/

open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP)
open IsaWitness.Release.Export.Access (AccessExit TrapProjection)
open IsaWitness.Release.Export.Access.AccessExit (closed trap)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Cycle.Proof.User.Syndrome (FormExitFP)
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Release.Export.Faults

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false

namespace AccessExit
variable {W : Footprint} {x : State}

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

theorem eodW (tr : TrapProjection) (b : Bool) {p : Prog} (h : AccessExit W x p) :
    AccessExit W x (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · exact closed.test (trap fun t _ hi => tr.bti t hi.1.1.1.1 hi.1.1.1.2.1) h

end AccessExit
end IsaWitness.Release.Export.Access
