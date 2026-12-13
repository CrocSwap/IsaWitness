/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Body
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.P.Base.Regs.SP

@[expose] public section

/-! # LOAD/STORE kit: writeback

The base-register update of the pre-index and post-index forms (`SP_set` or `X_set n`, the new base
UNKNOWN
when the decode's writeback-overlap choice says so), and the general family core for
`execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx` with every decode-time flag
symbolic:
`postindex`, `wback`, `wb_unknown`, `rt_unknown` and `tagchecked`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-! ## The writeback -/



/-! ## Loads and stores with every decode flag: the family core -/




end
end IsaWitness.Std.LdstKit
