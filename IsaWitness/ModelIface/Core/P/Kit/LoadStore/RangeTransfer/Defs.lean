/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs
public import IsaWitness.ModelIface.Core.P.Kit.RangeFold
public import IsaWitness.ModelIface.Core.P.Model.Run

@[expose] public noncomputable section

/-! Effectful finite Sail ranges with one ordered program continuation for each iteration. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.RangeTransfer




end IsaWitness.Std.RangeTransfer
