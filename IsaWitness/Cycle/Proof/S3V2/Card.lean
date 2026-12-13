/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Top

@[expose] public noncomputable section
/-! # IsaWitness.Cycle.Proof.S3V2.Card

NEW (SPRINT-90, D849 CP3, cycle-design): the thin S3 V2 statement `S3ClassifiedV2G canon` at the
signed scope `@LandScopeQ357S`, from the v10 whole-cycle assembly `s3ClassifiedScopedV2_proved`
(S3V2/Top) over the OPEN classes `S3V2Top.Leaves` and `S3V2Top.Facts canon`. The two statements
have the same text once v10's `S3Hyp inv` (at `fullInventory`) is read as `S3HypFullG canon inv`,
so the step is the identity. -/
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]

/-- **Thin S3 V2 (D849 CP3)** at the signed scope, from the OPEN classes. -/
theorem s3ClassifiedV2G_of_classes : S3ClassifiedV2G canon @LandScopeQ357S :=
  s3ClassifiedScopedV2_proved

end IsaWitness.Std.Cycle.Proof
