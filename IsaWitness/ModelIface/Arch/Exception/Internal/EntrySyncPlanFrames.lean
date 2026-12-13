/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesbControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RdFrames
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.NoUser

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The no-user and `rmte` frame facts of `entrySyncPlan`, verbatim from v10
`Arch.Exception.Internal.EntryIesbPrefix` (that module is not ported; D825). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

source_no_user entrySyncPlan_noUser : fun (el : BitVec 2) => entrySyncPlan el
source_projection_frame entrySyncPlan_rmte : fun (el : BitVec 2) => entrySyncPlan el using rmte

end IsaWitness.Std.Exception.Iesb
