/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkStageTwoFrame
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot"

source_footprint_frame stageOne_snapshot :
  (fun (fault : FaultRecord) (regime : Regime) (va : BitVec 64) (aligned : Bool)
    (acc : AccessDescriptor) => AArch64_S1Translate fault regime va aligned acc) using walkSnapshot

end IsaWitness.Std.UserView.Decode.CacheWalk
end
