/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3LandScope
public import IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Proof.S3Words
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords

/-!
# A30 satisfiability: the premises of `runScope_of_word` hold at the GB10 mapped state

The cycle is deterministic up to `__DecodeExecute` (every step is an `EStateM` result), so the executed word of a
run from a state is unique. At the GB10 mapped state the run reaches the fetch of the ADD word `0x91000000`, which is
none of the three excluded words; the full inventory is canonical. So both premises of `runScope_of_word` hold there,
with a real executed run.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CycleL2Sat IsaWitness.Chip.GB10.CycleEventsSat

namespace IsaWitness.Chip.GB10.LandScopeSat

set_option autoImplicit false
set_option maxRecDepth 20000

public section

/-- **The executed word of a run is unique**: two runs from `s` to `__DecodeExecute` fetch the same word. -/
theorem reachExec_word_unique {s sF sX sF' sX' : State} {drawn drawn' : __InstrEnc × BitVec 32} {w w' : BitVec 32}
    (h : ReachExec s sF sX drawn w) (h' : ReachExec s sF' sX' drawn' w') : w = w' := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, h0, h1, h2, h3, h4⟩, hF, -⟩ := h
  obtain ⟨s4', ⟨req', s0', s1', s2', s3', h0', h1', h2', h3', h4'⟩, hF', -⟩ := h'
  rw [h0] at h0'; cases h0'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  rw [h3] at h3'; cases h3'
  rw [h4] at h4'; cases h4'
  rw [hF] at hF'; cases hF'
  rfl

/-- **A30 premises, satisfiable**: at the GB10 mapped state, the full inventory is canonical, a real run reaches
`__DecodeExecute`, and every executed word avoids the three excluded words. -/
theorem runScope_of_word_premises_sat :
    ∃ (inv : InventoryWitnesses) (s : State),
      (∀ f w, inv f = some w → fullInventory f = some w) ∧
      (∃ sF sX drawn w, ReachExec s sF sX drawn w) ∧
      (∀ sF sX drawn w, ReachExec s sF sX drawn w →
        ImpDefSysWord w = false ∧ LdxpOverlap128Word w = false ∧ SysTagZeroWord w = false) := by
  obtain ⟨s4, sF, sX, drawn, hr, hF, hM⟩ := mapped_run
  have hR : ReachExec (Mapped.st false) sF sX drawn (Mapped.wordAt false) := ⟨s4, hr, hF, hM⟩
  refine ⟨fullInventory, Mapped.st false, fun _ _ h => h, ⟨sF, sX, drawn, _, hR⟩, ?_⟩
  intro sF' sX' drawn' w' h'
  rw [← reachExec_word_unique hR h']
  exact ⟨by decide, by decide, by decide⟩

end

end IsaWitness.Chip.GB10.LandScopeSat
