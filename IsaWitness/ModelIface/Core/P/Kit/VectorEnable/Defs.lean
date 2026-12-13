/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public noncomputable section

-- CORE: The model's current-EL execution-state and SVE/SME enable queries preserve registers and
-- consume ordered draws.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.VectorEnable












end IsaWitness.Std.VectorEnable
