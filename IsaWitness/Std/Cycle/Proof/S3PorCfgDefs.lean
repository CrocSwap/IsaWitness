/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3HypDefs

/-!
# Decision 321 (DISPRES W10b): the `POR_EL0` land premise

`S1PoeCfgAtStart`: every cycle start meeting the S3 hypothesis has neither `FEAT_S1PIE` nor `FEAT_S1POE`. With
`S3HypBase.el3SysTrapRes0` (decision 172) this makes `SCR_EL3.PIEn = 0`, the EL3 gate that traps every EL0
`MSR POR_EL0`. It is a chip identification fact, discharged by the GB10 chip card (`Chip/GB10/Data.lean`:
`FEAT_S1PIE`, `FEAT_S1POE` are `some false`). Definition only, so the land module can import it without the
system-register generator.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- **(decision 321) The `POR_EL0` land premise**: no `FEAT_S1PIE` and no `FEAT_S1POE` at any S3 cycle start. -/
def S1PoeCfgAtStart : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3Hyp inv s c acc → featureAt s.regs .FEAT_S1PIE = false ∧ featureAt s.regs .FEAT_S1POE = false

end IsaWitness.Std.Cycle.Proof
