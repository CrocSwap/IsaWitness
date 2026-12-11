/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import IsaWitness.Std.Model.Regime

/-! Register preservation for the SVE enable query. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

source_projection_frame sveEnabled_regs : (fun (el : BitVec 2) => IsSVEEnabled el) using (fun s : State => s.regs)

end IsaWitness.Std.Exception
