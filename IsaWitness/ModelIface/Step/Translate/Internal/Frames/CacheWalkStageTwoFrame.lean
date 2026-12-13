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

/- Stage-two address translation preserves every register outside the walk footprint,
including when it returns an error during a stage-one table walk. -/
source_footprint_frame stageTwo_snapshot :
  (fun (fault : FaultRecord) (ipa : AddressDescriptor) (s1 : Bool) (lvl : Option Int) (aligned : Bool)
    (acc : AccessDescriptor) => AArch64_S2Translate fault ipa s1 lvl aligned acc) using walkSnapshot
end IsaWitness.Std.UserView.Decode.CacheWalk
end
