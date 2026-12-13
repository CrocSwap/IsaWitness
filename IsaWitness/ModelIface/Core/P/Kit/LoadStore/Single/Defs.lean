/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs

@[expose] public section

/-! # LOAD/STORE kit: single-register transfers

Shared register writes (`setX`, `setSP`), the SPE sample tail every general-purpose load/store ends
with
(`speTail`), the base register with the SP alignment check (`baseProg`), and the family core for
`execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx`: the execute every general
unsigned-offset, pre-index and post-index LDR*/STR* decode calls (only PRFM calls the `_unsigned`
execute). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-! ## Register writes -/



/-! ## The SPE sample tail -/



/-! ## Base register -/



/-! ## Loads (immediate, unsigned offset): the family core -/


/-! ## Stores (immediate, unsigned offset): the family core -/


end
end IsaWitness.Std.LdstKit
