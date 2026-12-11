/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Defs.IndexedMemoryBranchScope
import all IsaWitness.Chip.GB10.ScalarIndexLiveness

public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10

theorem gb10IndexedMemoryBranchScope :
    IndexedMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs)
      GprReadReleaseBacking GprStoreReleaseScope where
  stackEntry := fun sites s cut first second rn regs ready off encoding matched =>
    indexedStackEntry_of_matches sites s cut first second rn regs ready off encoding matched
  takenBti := fun sites s cut regs ready off encoding matched =>
    indexedTakenBti_of_matches sites s cut regs ready off encoding matched
  loadRead := fun sites s cut first second tag post rn n offset regs positive ready off encoding matched backing =>
    backedIndexedLoad_of_matches sites s cut first second tag post rn n offset regs positive ready off encoding matched backing
  storeWrite := fun sites s cut first second tag post rtU rn n offset regs width ready off encoding matched backing =>
    backedIndexedStore_of_matches sites s cut first second tag post rtU rn n offset regs width ready off encoding matched backing

end IsaWitness.Chip.GB10
end
