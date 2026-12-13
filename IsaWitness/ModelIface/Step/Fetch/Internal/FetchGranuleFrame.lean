/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchReadGuards
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkPhysicalNoUser
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

theorem granuleCheck_noUser (address : AddressDescriptor) (access : AccessDescriptor) :
    NoUser (GranuleProtectionCheck address access) := by
  change NoUserBut noUserTag (GranuleProtectionCheck address access)
  cacheWalkPhysicalSource granuleCheckPhysicalSource physicalRead_noUser

source_projection_frame granuleCheck_snapshot :
  (fun (address : AddressDescriptor) (access : AccessDescriptor) =>
    GranuleProtectionCheck address access) using fetchGuards


end IsaWitness.Std.Exception
end
