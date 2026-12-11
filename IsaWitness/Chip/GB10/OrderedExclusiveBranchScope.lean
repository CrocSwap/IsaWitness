/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.OrderedMemoryLiveness
public import IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedExclusiveBttCatalogue
import all IsaWitness.Chip.GB10.OrderedMemoryLiveness
import all IsaWitness.Chip.GB10.ExclusiveMemoryLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit

namespace IsaWitness.Chip.GB10

theorem gb10OrderedMemoryBranchScope :
    OrderedMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs) GprReadReleaseBacking GprStoreReleaseScope where
  takenBti := fun s ready off encoding matched =>
    indexedTakenBti_of_matches [] s _ rfl ready off encoding matched
  stackEntry := fun rn s ready off encoding matched =>
    orderedStackEntry rn s ready off encoding matched
  read := fun {form} s rn bits va before ready off encoding matched width selected backing => by
    let cut := loadDecodeState form [] s
    have regs := selected.regs.trans (orderedBaseState_regs cut)
    obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
    exact orderedReadPayload backing rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width user halted quiet enc profile
  write := fun {form} s rn rt bits va before ready off encoding matched width selected backing => by
    let cut := loadDecodeState form [] s
    have regs := selected.regs.trans (orderedBaseState_regs cut)
    obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
    exact orderedStorePayload backing rfl rfl rfl rfl rfl _ width user halted quiet enc profile

theorem gb10ExclusiveMemoryBranchScope :
    ExclusiveMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs) ExclusiveLoadRelease ExclusiveStoreRelease where
  takenBti := fun s cut regs ready off encoding matched =>
    indexedTakenBti_of_matches [] s cut regs ready off encoding matched
  load := fun s cut rn rt acquire dsz width regs ready off encoding matched backing =>
    (exclusiveLoadBody s cut rn rt acquire dsz width regs ready off encoding matched backing).2
  store := fun s cut rn rs rt release rnUnknown rtUnknown dsz width regs ready off encoding matched backing =>
    (exclusiveStoreBody s cut rn rs rt release rnUnknown rtUnknown dsz width regs ready off encoding matched backing).2

end IsaWitness.Chip.GB10
end
