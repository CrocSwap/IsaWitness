/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundImp

/-!
# DISPRES W11 (decision 338): the land theorem with the decoded field ranges from the census

`s3_partTaken_bound_imp_of_closedPt` with the census for `CensusEncQ` (`census_enc`: `census_s3` and ct-1's
`EncCensus`), so `EncRange` is proved, not run scope. New file only.
-/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **S3 part-taken, census bound, field ranges from the census**. -/
theorem s3_partTaken_bound_enc :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree) (hSlow : S3CensusSlow.CensusSlow)
        (hEnc : EncCensus) =>
      s3_partTaken_final_scoped_enc (census_enc (S3PartTakenCensus.census_s3 hHeavy hSlow) hEnc)
        (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy) :=
  fun hMNS hHeavy hSlow hEnc => s3_partTaken_final_scoped_enc (census_enc (S3PartTakenCensus.census_s3 hHeavy hSlow) hEnc)
    (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy

/-- **The land theorem candidate** (W11; decisions 320, 322, 329, 331, 332, 335, 337, 338): binders
`hMNS hHeavy hSlow dcRes hEnc closed`. `hEnc` is ct-1's census of the decoded field ranges; `closed` is the per-state
closed dispatch fact (`sysRegDispatchClosedPt_of_parts`). -/
theorem s3_partTaken_bound_enc_of_closedPt :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hEnc : EncCensus) (closed : SysRegDispatchClosedPt) =>
      s3_partTaken_bound_enc hMNS hHeavy hSlow hEnc dcRes (sysRegCallsTImp_of_closedPt closed)) :=
  fun hMNS hHeavy hSlow dcRes hEnc closed =>
    s3_partTaken_bound_enc hMNS hHeavy hSlow hEnc dcRes (sysRegCallsTImp_of_closedPt closed)

end

end IsaWitness.Std.Cycle.Proof
