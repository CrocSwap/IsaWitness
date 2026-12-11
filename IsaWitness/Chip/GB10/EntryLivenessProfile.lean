/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The matched GB10 profile supplies the implementation facts the model reads
during ordinary AArch64 exception entry. -/
theorem entryLivenessConfig_of_matches {r : Regs} (matched : MatchesChipFull gb10 r) :
    EntryLivenessConfig r := by
  have core := matchesChip_of_full matched
  exact EntryLivenessConfig.intro
    (featureAt_of_allCores core gb10_aa64el0)
    (featureAt_of_commonFeature core (f := .FEAT_AA32EL0) (by decide))
    ⟨featureAt_of_allCores core gb10_aa32el1, featureAt_of_allCores core gb10_aa32el2,
      featureAt_of_allCores core gb10_aa32el3⟩
    (featureAt_of_allCores core gb10_no_sme)
    (featureAt_of_commonFeature core gb10_no_rme)
    (featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide))
    (featureAt_of_commonFeature core (f := .FEAT_BRBE) (by decide))
    (gb10_no_gcs matched)
    (gb10_implementationParameters matched)

end IsaWitness.Chip.GB10
end
