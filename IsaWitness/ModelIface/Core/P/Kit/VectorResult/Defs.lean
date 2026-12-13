/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.P.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore

@[expose] public noncomputable section

-- CORE: A SIMD result runs after the common access gates and consumes its fixed computation draws.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.VectorResult




end IsaWitness.Std.VectorResult
