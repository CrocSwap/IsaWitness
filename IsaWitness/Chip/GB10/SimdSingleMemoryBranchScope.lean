/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdSignedMemoryBtt
public import IsaWitness.Chip.GB10.SimdRegisterMemoryBtt
public import IsaWitness.Chip.GB10.SimdUnsignedMemoryBtt
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.SimdFpSignedLiveness

public section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10

theorem gb10SimdSingleMemoryBranchScope :
    SimdSingleMemoryBranchScope (fun s => MatchesChipFull gb10 s.regs)
      SignedSimdReleaseBacking RegisterSimdReleaseBacking SimdReadReleaseBacking SimdStoreReleaseScope where
  bti := fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched
  fp := fun sites s ready off latch matched => gb10_fpAccessEdge_atPrefix sites s ready off latch matched
  signedStack := fun s mode rn ready off latch matched => signedStack_of_matches s mode rn ready off latch matched
  registerStack := fun s rn ready off latch matched => gb10SimdRegisterStack s rn ready off latch matched
  unsignedStack := fun s rn ready off latch matched => simdFp_stack_at s rn ready off latch matched
  signedMemory := fun mode load rn rt offset size s ready off latch matched backing =>
    gb10SimdSignedMemory mode load rn rt offset size s ready off latch matched backing
  registerMemory := fun load rn rm rt options scale size s ready off latch matched backing =>
    gb10SimdRegisterMemory load rn rm rt options scale size s ready off latch matched backing
  readMemory := gb10SimdReadMemory
  storeMemory := gb10SimdStoreMemory

end IsaWitness.Chip.GB10
end
