/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntrySecurityEffectiveNsFrame
import IsaWitness.Std.Kit.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Exception.Iesb.effectiveNs_frame" in
source_projection_frame securityAt_frame : (fun (el : BitVec 2) => SecurityStateAtEL el)
  using (fun s : State => (s.regs, s.mem, s.tags, s.events))

end IsaWitness.Std.Exception.Iesb
