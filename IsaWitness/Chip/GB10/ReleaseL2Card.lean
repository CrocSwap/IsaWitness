/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeFixture
public import IsaWitness.Std.Release.Card.Internal.L1Card

public section
open IsaWitness.Std
namespace IsaWitness.Chip.GB10

/-- GB10 release L2 evidence. The PMU is documented per core kind. Its deployed
counter count is unmeasured. The fixture exercises the model and the program inputs. -/
noncomputable def releaseL2Card : List L1.Obligation := [
  ⟨"GB10 release L1 feature and readiness discharge", some ⟨_, @gb10_discharges_release_L1⟩⟩,
  ⟨"PMU event counters, deployed value unmeasured, documented choices X925 {6, 31}, A725 {6, 20}",
    some ⟨_, @releasePmuOptions_of_census⟩⟩,
  ⟨"VHE translation configuration at the selected lower-half VA", some ⟨_, @ReleaseL1Discharge.lowerWalk⟩⟩,
  ⟨"EL0 decoder readiness from the selected Linux instruction inputs", some ⟨_, @ReleaseL1Discharge.instruction⟩⟩,
  ⟨"Selected decoder outcome at the actual program counter", some ⟨_, @ReleaseL1Discharge.selectedAtFetch⟩⟩,
  ⟨"Instruction-fetch configuration and physical read backing", some ⟨_, @ReleaseL1Discharge.fetchMemory⟩⟩,
  ⟨"GB10 routed IESB entry restores the register footprint", some ⟨_, @ReleaseL1Discharge.routed⟩⟩,
  ⟨"Post-translation GB10 RAM reads are non-MMIO and return Fault_None", some ⟨_, @ReleaseL1Discharge.read⟩⟩,
  ⟨"Joint GB10 VHE instruction, data-read and exception-entry fixture", some ⟨_, ReleaseFixture.joint⟩⟩
]

end IsaWitness.Chip.GB10
end
