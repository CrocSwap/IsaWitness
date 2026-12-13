/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Lemmas

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubShift (readsList readsList_bti writeX64 set_back set_after)
set_option autoImplicit false

namespace IsaWitness.Std.GprResult


end IsaWitness.Std.GprResult
