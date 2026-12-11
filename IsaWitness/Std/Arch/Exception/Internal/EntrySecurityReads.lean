/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.RdFrames
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Register frame for the effective SCR security bit. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

source_projection_frame effectiveNs_regs : EffectiveSCR_EL3_NS () using (fun s : State => s.regs)

end IsaWitness.Std.Exception.Iesb
