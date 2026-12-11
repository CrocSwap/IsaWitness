/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.GcsPush

@[expose] public section

open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
namespace IsaWitness.Std.Forms.Branch.PAuth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Memory.config_occ" in
source_success_projection_frame authIA_success_frame :
  (fun (ptr modifier : BitVec 64) (combined : Bool) => AuthIA ptr modifier combined) using Memory.callConfig

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Memory.config_occ" in
source_success_projection_frame authIB_success_frame :
  (fun (ptr modifier : BitVec 64) (combined : Bool) => AuthIB ptr modifier combined) using Memory.callConfig

end IsaWitness.Std.Forms.Branch.PAuth
