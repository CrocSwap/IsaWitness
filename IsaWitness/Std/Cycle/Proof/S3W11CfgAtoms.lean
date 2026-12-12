/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises

/-!
# DISPRES W11: the configuration atoms of the land scope (decisions 313, 316)

`MDSCR_EL1.EnSPM = 0` and `PMUSERENR_EL0.SW = 0` as `Atom`s. (Their earlier homes `S3SysSpmCfgV2` /
`S3PartTakenBoundNoDisp` were deleted from main with the vacuous global premises, D334.) New file only.
-/

public section

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The EL0 system-PMU access atom: `MDSCR_EL1.EnSPM` (bit 34) is `0`. -/
def enSpmAtom : Atom := .sys64 .MDSCR_EL1 34 1 0#1

/-- The EL0 software-increment access atom: `PMUSERENR_EL0.SW` (bit 1) is `0`. -/
def pmuSwAtom : Atom := .sys64 .PMUSERENR_EL0 1 1 0#1

end IsaWitness.Std.Cycle.Proof
