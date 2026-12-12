module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
public import IsaWitness.Std.Cycle.Proof.S3CensusInventory

/-! # S3 part-taken with the census bound (decision 147)

`s3_partTaken_final` with `census` (`census_s3`; its heavy-form `Raises` arms are proved, decision 214) and
`drawsSafe` (`drawsSafe_s3`) supplied, and `ModelCallsNoSee` proved (decision 235). The residuals left are the
named ones of `s3_partTaken_final`, minus the two census gaps and those two. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof

public section

/-- **S3 part-taken at `PartTakenQ`, census bound**: `s3_partTaken_final` with `census := census_s3 hSlow` and
`drawsSafe := drawsSafe_s3`. -/
theorem s3_partTaken_bound :
    type_of% (fun (hSlow : S3CensusSlow.CensusSlow) =>
      s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow)) :=
  fun hSlow => s3_partTaken_final_scoped (S3PartTakenCensus.census_s3 hSlow) (S3PartTakenCensus.drawsSafe_s3 hSlow)

end

end IsaWitness.Std.Cycle.Proof
