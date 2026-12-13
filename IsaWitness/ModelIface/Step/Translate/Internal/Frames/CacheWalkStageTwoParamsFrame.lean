/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

source_footprint_frame stageTwoParams_snapshot :
  (fun (ss : SecurityState) (pas : PASpace) (s1 : Bool) =>
    AArch64_GetS2TTWParams ss pas s1) using walkSnapshot
end IsaWitness.Std.UserView.Decode.CacheWalk
end
