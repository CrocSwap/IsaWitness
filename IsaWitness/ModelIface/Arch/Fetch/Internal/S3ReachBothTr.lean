/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfgB
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsbB
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3ReachBoth
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

/- Translation preserves the configuration and ESB projections together. -/
def views (s : State) := (S3ReachCfg.cfgProj2 s, S3ReachEsb.esbProj2 s)

source_success_projection_frame translate :
  fun (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) (n : Int) =>
    AArch64_TranslateAddress va acc a n using views

end IsaWitness.ModelIface.Arch.S3ReachBoth
