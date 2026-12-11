/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.Std.Kit.Core.ObservationFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryRestore
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkReadiness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option Elab.async false

source_footprint_frame cacheAlign_snapshot :
  (fun (acc : AccessDescriptor) (aligned : Bool) (ntlsmd : BitVec 1) (mem : MemoryAttributes) =>
    AArch64_S1HasAlignmentFault acc aligned ntlsmd mem) using walkSnapshot


end IsaWitness.Std.UserView.Decode.CacheWalk
end
