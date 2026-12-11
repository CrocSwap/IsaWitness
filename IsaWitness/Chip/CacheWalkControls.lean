/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkReadiness
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkReadiness
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Chip.Discharge
import all IsaWitness.Chip
public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Chip
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- The instruction encoding latch survives every walk exit. -/
theorem cacheWalk_latch {s t : State} (frame : walkSnapshot t = walkSnapshot s)
    (enc : ThisInstrA64 s.regs) : ThisInstrA64 t.regs := by
  have regEq := (walkReg_eq s.regs t.regs).trans (patch_actual frame)
  rw [← regEq]
  exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 enc)

/-- All chip ID rows, features, and vector-length parameters survive the walk. -/
theorem cacheWalk_matches (chip : ChipProfile) {s t : State} (frame : walkSnapshot t = walkSnapshot s)
    (matched : MatchesChipFull chip s.regs) : MatchesChipFull chip t.regs := by
  have regEq := (walkReg_eq s.regs t.regs).trans (patch_actual frame)
  rw [← regEq]
  obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := matched
  refine ⟨i, ⟨midr, revidr, ?_⟩, sve, sme⟩
  intro f v hf
  exact feat f v hf

end IsaWitness.Chip
end
