/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Defs.ScalarMemoryBranchScope
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10

theorem gb10ScalarMemoryBranchScope :
    ScalarMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs)
      GprReadReleaseBacking GprStoreReleaseScope where
  bti := fun sites s ready off encoding matched =>
    gb10_takenBtiEdge_of_matches sites s ready off encoding matched
  branchTargetTaken := fun {form} sites s ready off encoding matched => by
    let t := loadDecodeState form sites s
    obtain ⟨user, halted, quiet, latch, profile⟩ :=
      decodedLoadEntryInputs sites s t rfl ready off encoding matched
    exact gb10_branchTargetException_taken (pcBits t) t user halted quiet latch profile
  stackEntry := fun sites s first second rn ready off encoding matched =>
    loadStackEntry_of_matches sites s first second rn ready off encoding matched
  loadRead := fun sites s first second tag rn n offset positive ready off encoding matched backing =>
    backedLoad_of_matches sites s first second tag rn n offset positive ready off encoding matched backing
  storeWrite := fun sites s first second tag rn rt dsz offset width ready off encoding matched backing =>
    backedStore_of_matches sites s first second tag rn rt dsz offset width ready off encoding matched backing

end IsaWitness.Chip.GB10
end
