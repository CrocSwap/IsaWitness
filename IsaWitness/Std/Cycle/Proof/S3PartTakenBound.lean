module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3CensusInventory

/-! # S3 part-taken with the census bound (decision 147)

`s3_partTaken_final` with `census` (`census_s3`, whose heavy-form `Raises` arms come from the
`HeavyFormsSeeFree` residual) and `drawsSafe` (`drawsSafe_s3`) supplied. The residuals left are the
named ones of `s3_partTaken_final`, minus the two census gaps. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof

public section

/-- **S3 part-taken at `PartTakenQ`, census bound**: `s3_partTaken_final` with `census := census_s3 hHeavy` and
`drawsSafe := drawsSafe_s3`. -/
theorem s3_partTaken_bound :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree) (hSlow : S3CensusSlow.CensusSlow) =>
      s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy) :=
  fun hMNS hHeavy hSlow => s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy

/-- **Scoped S3 part-taken, census bound** (decision 159.3): `s3_partTaken_final_scoped` (no `MemCallRes`; the
conclusion `PartTakenScoped` carries the run hypothesis `CallArgs MemScopeQ`) with census and drawsSafe bound. -/
theorem s3_partTaken_bound_scoped :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree) (hSlow : S3CensusSlow.CensusSlow) =>
      s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy) :=
  fun hMNS hHeavy hSlow => s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hHeavy hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow) hMNS hHeavy

end

end IsaWitness.Std.Cycle.Proof
