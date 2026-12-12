/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
public import IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Std.Cycle.Proof.S3CensusInventory
public import IsaWitness.Std.Cycle.Proof.S3PorCfgDefs

/-!
# DISPRES-90 W11 (decisions 313, 315, 316, 320): the land theorem without the dispatch residual, widened scope

`s3_partTaken_bound` over `s3_partTaken_final_scoped_imp` (decision 320: `MRS` / `MSR` into the IMPLEMENTATION DEFINED
space are out of the run scope, implied by the signed word premise `noImpDefSys`). Gap 11R is supplied from the land
premises `SpmCfgAtStart`, `PmuSwCfgAtStart` and `S1PoeCfgAtStart` (decision 321, discharged by the GB10 chip card) by the closed dispatch fact (a hook until it lands). New file only.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **S3 part-taken, census bound, widened scope**: `s3_partTaken_final_scoped_imp` with the census supplied. -/
theorem s3_partTaken_bound_imp :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree) (hSlow : S3CensusSlow.CensusSlow) =>
      s3_partTaken_final_scoped_imp (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy) :=
  fun hMNS hHeavy hSlow => s3_partTaken_final_scoped_imp (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy

/-- **The land theorem candidate** (W11; decisions 320, 322 and the pointwise configuration scope): binders
`hMNS hHeavy hSlow dcRes closed`, where `closed` is the per-state closed dispatch fact (a hook until
`Dispatch/Closed.lean` lands). The configuration atoms are run scope (`CfgScope`), not premises. -/
theorem s3_partTaken_bound_imp_of_closedPt :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (closed : SysRegDispatchClosedPt) =>
      s3_partTaken_bound_imp hMNS hHeavy hSlow dcRes (sysRegCallsTImp_of_closedPt closed)) :=
  fun hMNS hHeavy hSlow dcRes closed => s3_partTaken_bound_imp hMNS hHeavy hSlow dcRes (sysRegCallsTImp_of_closedPt closed)

end

end IsaWitness.Std.Cycle.Proof
