/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.P.Model.Run

@[expose] public noncomputable section

/-!
# Model functions that never return normally

`AlwaysErr m`: every run of `m` ends in an error. `ae_auto [lemmas]` proves it structurally (binds, `if`, `let`/`have`,
`do` join points, `match`), closing leaves with the given lemmas; it builds the proof term directly, with no
unification search, so it scales to long model bodies. Exception entry (`AArch64_TakeException` and its debug-state
variant, and the branch-target exception) never returns normally: after entry the model throws
`Error_ExceptionTaken`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std


end IsaWitness.Std
