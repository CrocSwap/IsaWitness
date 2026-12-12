/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3ScopedV2Assembly
public import IsaWitness.Std.Cycle.Proof.S3FormRunClosed
public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundFinalV2
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2F
public import IsaWitness.Std.Cycle.Proof.S3WitnessedFull

import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Whole-cycle classification with the D363 configuration and structural program scope. -/
public theorem s3ClassifiedScopedV2_proved : S3ClassifiedScopedV2 @LandScopeQ357S :=
  s3ClassifiedScopedV2_of_parts formRun_scoped_closed s3_partTaken_bound_finalV2
    SeeRetryV2F.s3_partSeeRetryV2_proved

/-- For the full inventory, every existing retry target is witnessed. -/
public theorem s3ClassifiedFullV2 (real : Type) [SailReal real] [SailReal.Laws real]
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3Hyp fullInventory s c acc) (hCfg : CfgScope s)
    (hS : S3RunScope real (@LandScopeQ357S) fullInventory s) :
    S3ConclusionV2 real fullInventory s c acc :=
  s3ClassifiedScopedV2_proved real fullInventory s c acc H hCfg (witnessedRetry_full s c acc) hS

end IsaWitness.Std.Cycle.Proof
