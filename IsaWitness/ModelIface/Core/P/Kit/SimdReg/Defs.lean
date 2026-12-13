/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.P.Model.Agree

@[expose] public noncomputable section

-- CORE: The SIMD register is a slice of Z, and a vector write restores exactly that register.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg





end IsaWitness.Std.SimdReg
