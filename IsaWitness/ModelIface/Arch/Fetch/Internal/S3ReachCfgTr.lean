/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfgB
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3ReachCfg
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

source_success_projection_frame translate_cfg :
  fun (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) (n : Int) =>
    AArch64_TranslateAddress va acc a n using cfgProj2

end IsaWitness.ModelIface.Arch.S3ReachCfg
