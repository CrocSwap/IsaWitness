/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.P.Model.Closure.Core

@[expose] public noncomputable section

/-! Contracts for Sail actions whose only errors are architectural exceptions. The normal and
exceptional predicates retain the state facts needed by subsequent model guards. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly

set_option autoImplicit false




end IsaWitness.Std.Kit.Closure.UserOnly
end
