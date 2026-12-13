/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Spsr
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

source_projection_frame spsrBlock_regs : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using (fun s : State => s.regs)

end IsaWitness.Std.Exception
