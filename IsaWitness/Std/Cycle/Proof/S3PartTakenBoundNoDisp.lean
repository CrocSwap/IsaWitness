/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBound
public import IsaWitness.Std.Cycle.Proof.S3SysSpmCfgV2

/-!
# DISPRES-90 W11 (decisions 313, 315): the land theorem without the dispatch residual

`s3_partTaken_bound` has the binder `dispRes : SysRegDispatchRes`. Decision 315 (Doug) replaces it by the land premises
`SpmCfgAtStart` (`S3SysSpmCfgV2`: `MDSCR_EL1.EnSPM = 0` at every S3 cycle start) and, decision 316, `PmuSwCfgAtStart`
(`PMUSERENR_EL0.SW = 0`): kernel-maintained configuration atoms of the same class as the bits `S3Hyp` already carries,
discharged at L4. The closed dispatch fact
(`sysRegDispatchRes_of_spmCfg`, `Dispatch/Closed.lean`) turns it into `SysRegDispatchRes`. Until that lands, the land
theorem here takes it as a hook (`SpmDispatchHook`), and the final version is a one-line instantiation. No
dispatch-family premise (`SysRegDispatchRes`, `OpenRootsOK`, `UnallocOK`, `SpmOffAt`) is left. New file only.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The EL0 software-increment access atom: `PMUSERENR_EL0.SW` (bit 1) is `0` (EL0 writes to `PMSWINC_EL0` trap; the Linux
value: the kernel never sets it). -/
def pmuSwAtom : Atom := .sys64 .PMUSERENR_EL0 1 1 0#1

/-- **(decision 316) `PMUSERENR_EL0.SW = 0` at every S3 cycle start**: a kernel-maintained configuration atom, the same
class as `SpmCfgAtStart` (decision 315) and the `PMUSERENR_EL0` bits `S3Hyp.pmuUserOff` carries; discharged at L4. -/
def PmuSwCfgAtStart : Prop :=
  ∀ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3Hyp inv s c acc → pmuSwAtom.holds s.regs = true

/-- The shape of the closed dispatch fact (burn-5 W1-W9, with the `PMSWINC` rule of surge-stageb): the dispatch residual
from the two configuration atoms at the cycle start. -/
abbrev SpmDispatchHook : Prop := SpmCfgAtStart → PmuSwCfgAtStart → SysRegDispatchRes

/-- The dispatch fact over `GapCtxV2` (the statement of `sysRegDispatchResV2_closed`, burn-5 W1-W9). -/
abbrev SysRegDispatchResV2 : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtxV2 W sX → WriteFpOK W → W.Pairwise Exception.Disj →
    sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX

/-- A `GapCtxV2` dispatch fact gives the hook: from `SpmCfgAtStart`, every `GapCtx` is a `GapCtxV2`
(`gapCtxV2_of_gapCtx`). -/
theorem spmDispatchHook_of_v2 (hDisp : SysRegDispatchResV2) : SpmDispatchHook :=
  fun hspm _ _ _ hC hW hD ha64 => hDisp (gapCtxV2_of_gapCtx hspm hC) hW hD ha64

/-- **The land theorem, dispatch fact as a hook** (W11, decision 315): `s3_partTaken_bound` with `dispRes` supplied
from the land premise `SpmCfgAtStart` by the closed dispatch fact. -/
theorem s3_partTaken_bound_of_spmHook :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hspm : SpmCfgAtStart) (hpmu : PmuSwCfgAtStart)
        (hDisp : SpmDispatchHook) =>
      s3_partTaken_bound hMNS hHeavy hSlow dcRes (hDisp hspm hpmu)) :=
  fun hMNS hHeavy hSlow dcRes hspm hpmu hDisp => s3_partTaken_bound hMNS hHeavy hSlow dcRes (hDisp hspm hpmu)

end

end IsaWitness.Std.Cycle.Proof
