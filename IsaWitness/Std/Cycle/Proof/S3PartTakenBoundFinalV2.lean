/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357CfgW
public import IsaWitness.Std.Cycle.Proof.S3CensusEncFinalV2
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3DcClosed

namespace IsaWitness.Std.Cycle.Proof

/-- Input-free taken bound. The configuration applies at the actual start.
The program scope carries the structural exclusions, including D357. -/
public theorem s3_partTaken_bound_finalV2 : PartTakenScopedByCfg @LandScopeQ357S :=
  s3_partTaken_final_scoped357CfgW S3PartTakenCensusV2.census_enc_v2
    S3PartTakenCensusV2.drawsSafe_s3_free dcLeavesResV2_proved

end IsaWitness.Std.Cycle.Proof
