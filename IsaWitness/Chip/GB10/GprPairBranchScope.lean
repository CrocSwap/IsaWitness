/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Chip.GB10.LdpswLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.GprPairBttCatalogue
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Chip.GB10.LdpswLiveness

public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10

theorem gb10GprPairBranchScope :
    GprPairBranchScope (fun s => MatchesChipFull gb10 s.regs)
      GprPairReadReleaseBacking GprPairStoreReleaseScope SignedPairReleaseBacking where
  bti := fun sites s ready off encoding matched =>
    gb10_takenBtiEdge_of_matches sites s ready off encoding matched
  bumpedBti := fun s cut regs ready off encoding matched =>
    indexedTakenBti_of_matches [] s cut regs ready off encoding matched
  lse2 := fun _ matched => featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  stackEntry := fun s cut rn regs ready off encoding matched =>
    pairStackEntry_of_matches s cut rn regs ready off encoding matched
  read := fun s regs ready off encoding matched backing data gpr unordered width => by
    obtain ⟨user, halted, quiet, latch, profile⟩ := decodedLoadEntryInputs [] s _ regs ready off encoding matched
    exact pairReadNormalOrFault backing data gpr unordered width user halted quiet latch profile
  write := fun s regs ready off encoding matched backing store gpr value width => by
    obtain ⟨user, halted, quiet, latch, profile⟩ := decodedLoadEntryInputs [] s _ regs ready off encoding matched
    exact pairStoreNormalOrFault backing store gpr value width user halted quiet latch profile
  signedRead := fun s regs ready off encoding matched backing gpr data unordered => by
    obtain ⟨user, halted, quiet, latch, profile⟩ := decodedLoadEntryInputs [] s _ regs ready off encoding matched
    exact signedPairRead_release backing gpr data unordered (dataAbortEntry_at_matches gpr user halted quiet latch profile)

end IsaWitness.Chip.GB10
end
