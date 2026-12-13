/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0

@[expose] public section

/-!
# LOAD/STORE kit: Ordered (`LDAR*`, `STLR*`, `LDLAR*`, `STLLR*`) and RCpc (`LDAPR*`)

Provides:
* `speExtendedTail` / `speExtendedTail_run`: shared SPE profiling tail for Ordered, RCpc, LSE
Atomics, and Exclusives.
* `baseProg_run`: shared base-address (`SP` + `CheckSPAlignment` when `Rn = 31`, else `X[Rn]`) proof
helper.
* `orderedLoadProg` / `orderedLoad_run`: all 6 ordered/LOR load forms (`LDAR`, `LDARB`, `LDARH`,
`LDLAR`, `LDLARB`, `LDLARH`).
* `orderedStoreProg` / `orderedStore_run`: all 6 ordered/LOR store forms (`STLR`, `STLRB`, `STLRH`,
`STLLR`, `STLLRB`, `STLLRH`).
* `rcpcLoadProg` / `rcpcLoad_run`: all 3 RCpc load forms (`LDAPR`, `LDAPRB`, `LDAPRH`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section


/-! ## Ordered / LOR Loads (`LDAR`, `LDARB`, `LDARH`, `LDLAR`, `LDLARB`, `LDLARH`) -/

/-! ## Ordered / LOR Stores (`STLR`, `STLRB`, `STLRH`, `STLLR`, `STLLRB`, `STLLRH`) -/

/-! ## RCpc Loads (`LDAPR`, `LDAPRB`, `LDAPRH`) -/

end
end IsaWitness.Std.LdstKit
