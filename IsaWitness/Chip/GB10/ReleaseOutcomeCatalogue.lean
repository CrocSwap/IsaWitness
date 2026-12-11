/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseProjection
import all IsaWitness.Chip.GB10.ReleaseProjection
import all IsaWitness.Std.UserView.UserView.ReleaseProjection
public import IsaWitness.Chip.GB10.ReleaseHintOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseHintOutcomeRows
public import IsaWitness.Chip.GB10.ReleasePlainOutcomeRows
import all IsaWitness.Chip.GB10.ReleasePlainOutcomeRows
public import IsaWitness.Chip.GB10.ReleaseScalarOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseScalarOutcomeRows
public import IsaWitness.Chip.GB10.ReleaseGprMemoryRows
import all IsaWitness.Chip.GB10.ReleaseGprMemoryRows
public import IsaWitness.Chip.GB10.ReleaseOrderedMemoryRows
import all IsaWitness.Chip.GB10.ReleaseOrderedMemoryRows
public import IsaWitness.Chip.GB10.ReleaseSimdMemoryRows
import all IsaWitness.Chip.GB10.ReleaseSimdMemoryRows
public import IsaWitness.Chip.GB10.ReleaseSystemOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseSystemOutcomeRows
public import IsaWitness.Chip.GB10.ReleaseSharedOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseSharedOutcomeRows

public section
open IsaWitness.Std
namespace IsaWitness.Chip.GB10
set_option maxRecDepth 20000

/-- The release forms for which the finite selected-decoder catalogue has an
architectural SError and readiness receipt covering the form's operands. -/
noncomputable def gb10ReleaseOutcomeRows : List ReleaseOutcomeForm :=
  releaseGprOutcomeRows ++ releaseScalarOutcomeRows ++ releaseGprMemoryRows ++
  releaseOrderedMemoryRows ++ releaseSimdMemoryRows ++ releaseVectorOutcomeRows ++ releaseSystemOutcomeRows ++
  releasePlainOutcomeRows ++ releaseHintOutcomeRows

def releaseOutcomePending : List Form := []

theorem releaseOutcomeLedger_length : gb10ReleaseForms.length = 236 := by
  decide +kernel

theorem gb10ReleaseOutcomeRows_length : gb10ReleaseOutcomeRows.length = 236 := by
  rfl

theorem releaseOutcomePending_length : releaseOutcomePending.length = 0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem gb10_release_outcome_audit :
    let checked := gb10ReleaseOutcomeRows.map (fun r => r.form.ctorIdx)
    let ledger := gb10ReleaseForms.map Form.ctorIdx
    checked.Nodup ∧ ledger.Nodup ∧
      gb10ReleaseForms.filter (fun f => !checked.contains f.ctorIdx) = releaseOutcomePending ∧
      checked.all ledger.contains = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rfl
  · decide +kernel

end IsaWitness.Chip.GB10
end
