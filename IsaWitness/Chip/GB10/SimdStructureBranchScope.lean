/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdMultipleStructureBtt
public import IsaWitness.Chip.GB10.SimdSingleStructureBtt
import all IsaWitness.Chip.GB10.SimdStructureLiveness

public section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10

theorem gb10SimdStructureBranchScope :
    SimdStructureBranchScope (fun s => MatchesChipFull gb10 s.regs)
      MultipleStructureRelease SingleStructureRelease StructureAccessReachable where
  bti := fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched
  access := fun sites s ready off latch matched => gb10_advSimdAccessEdge_atPrefix sites s ready off latch matched
  stack := fun sites drawSites s rn ready off latch matched => structureStack_at sites drawSites s rn ready off latch matched
  initial := fun _ _ _ _ _ _ _ initial _ _ _ => initial
  vectorFrame := fun _ _ reached mem preserved => structureReachable_vector reached mem preserved
  multipleLanes := fun sites s ready off latch matched load rn post sz format backing =>
    gb10SimdMultipleStructureLanes sites s ready off latch matched load rn post sz format backing
  singleLanes := fun sites s ready off latch matched load rn post format rt backing =>
    gb10SimdSingleStructureLanes sites s ready off latch matched load rn post format rt backing

end IsaWitness.Chip.GB10
end
