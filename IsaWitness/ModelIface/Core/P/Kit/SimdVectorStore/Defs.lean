/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.P.Kit.SimdReg
public import IsaWitness.ModelIface.Core.P.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.P.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep

@[expose] public noncomputable section

-- CORE: Length selection and SVE enablement consume only draw sites before the framed Z register
-- update.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg



end IsaWitness.Std.SimdReg
