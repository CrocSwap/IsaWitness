/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundEnc
public import IsaWitness.Std.Cycle.Proof.S3CensusEncV2

/-!
# DISPRES W11 (decision 338): the land theorem with the field-range census discharged

`s3_partTaken_bound_enc_of_closedPt` with `hEnc` supplied by ct-1 / lane-a3's census (`census_encQ`). New file only.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The decoded field ranges, from the census (ct-1 `census_encQ`, lane-a3 `S3CensusEncSystem`). -/
theorem encCensus_proved : EncCensus := fun _ _ _ _ H => census_encQ H

/-- **The land theorem candidate** (W11): binders `hMNS hHeavy hSlow dcRes closed`; `closed` is the per-state closed
dispatch fact (`sysRegDispatchClosedPt_of_parts`), the remaining dispRes residual. -/
theorem s3_partTaken_bound_of_closedPt :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (closed : SysRegDispatchClosedPt) =>
      s3_partTaken_bound_enc_of_closedPt hMNS hHeavy hSlow dcRes encCensus_proved closed) :=
  fun hMNS hHeavy hSlow dcRes closed => s3_partTaken_bound_enc_of_closedPt hMNS hHeavy hSlow dcRes encCensus_proved closed

end

end IsaWitness.Std.Cycle.Proof
