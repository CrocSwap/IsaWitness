/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.AtomicMemoryLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryBttCatalogue
import all IsaWitness.Chip.GB10.AtomicMemoryLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness

public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10

theorem gb10AtomicMemoryBranchScope :
    AtomicMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs) AtomicReleaseBacking where
  bumpedBti := fun s cut regs ready off encoding matched =>
    indexedTakenBti_of_matches [] s cut regs ready off encoding matched
  lse := fun _ matched =>
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  stackEntry := fun site cut rn s decoded ready off encoding matched =>
    atomicStackEntry site cut rn s decoded ready off encoding matched
  payloadReady := fun {form} site cut rn s op acquire release {bits n} word width decoded ready off encoding matched backing =>
    atomicPayload_of_backing site cut rn s op acquire release (bits := bits) (n := n) word width decoded ready off encoding matched backing

end IsaWitness.Chip.GB10
end
