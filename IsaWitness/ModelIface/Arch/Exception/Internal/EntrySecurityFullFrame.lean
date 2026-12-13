/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityEffectiveNsFrame
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Exception.Iesb.effectiveNs_frame"
    in
source_projection_frame securityAt_frame : (fun (el : BitVec 2) => SecurityStateAtEL el)
  using (fun s : State => (s.regs, s.mem, s.tags, s.events))

end IsaWitness.Std.Exception.Iesb
