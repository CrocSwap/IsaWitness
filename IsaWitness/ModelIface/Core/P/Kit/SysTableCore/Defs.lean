/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.P.Kit.SysTable

@[expose] public section

/-! Shared source-wrapper equations for the keyed EL0 system-register table. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false





end
end IsaWitness.Std.SysTable
