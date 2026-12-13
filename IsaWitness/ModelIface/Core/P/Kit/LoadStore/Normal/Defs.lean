/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback

@[expose] public noncomputable section

/-! # LOAD/STORE kit: unscaled immediate (LDUR*, STUR*)

`execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal` is the shared
single-register body
`ldstBody` at draws 4614/4615 (`normal_eq`). The decodes fix `wback` and `postindex` false and
tag-check when
`n != 31`.

* `loadN_run` / `storeN_run`: the execute as `loadProg 4614 4615` / `storeProg 4614 4615`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

def normMsgS : String := "sail-inputs/15-instrs64.sail:37529.72-37529.73"
def normMsgZ : String := "sail-inputs/15-instrs64.sail:37532.73-37532.74"

end IsaWitness.Std.LdstKit
