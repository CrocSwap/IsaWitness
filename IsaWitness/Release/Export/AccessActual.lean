/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.GuardActual
public import IsaWitness.Release.Export.CheckedFpFamilies
public import IsaWitness.Release.Export.CheckedCrypto
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (AccessExit CheckedAccess FpEntry)
open IsaWitness
open IsaWitness.Release
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : FpEntry := fpEntry

variable {W : Footprint} {x : State} {real : Type} [SailReal real]

theorem AccessExit.fmadd_actual [SailReal.Laws real] (f : Fmadd.Fields) :
    AccessExit W x (Fmadd.program real f) :=
  IsaWitness.Release.Export.Access.AccessExit.fmadd trapProjection real f

theorem checkedFpFamilies_actual : CheckedAccess formsFpFamilies :=
  checkedFpFamilies trapProjection

end IsaWitness.Release.Export.Access
