/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.ReleaseGprDecode
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.ReleaseGprDecode
import all IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10

private def gprOutcomeRow (r : {r // r ∈ gprForms}) : ReleaseOutcomeForm where
  form := r.val.form
  fields := r.val.fields
  encode := r.val.encode
  side := fun _ _ Extra x s =>
    let after := BtiStep.bumpsState r.val.sites {s with regs := Register.SEE.set r.val.form.seeIndex s.regs}
    Extra after ∧ ∀ t, r.val.body x after = .ok () t → Extra t
  outcome := by
    intro real inst laws Extra x s ready phase latch matched word side
    exact gb10_gprDecode_selected s phase latch ⟨r.val, r.property, x, word, ready, matched, side⟩

noncomputable def releaseGprOutcomeRows : List ReleaseOutcomeForm :=
  gprForms.attach.map gprOutcomeRow

private def vectorOutcomeRow (r : VectorDecodeReadyForm) : ReleaseOutcomeForm where
  form := r.form
  fields := r.fields
  encode := r.encode
  side := fun real _ Extra x s => SelectedExtraAt (real := real) Extra (r.encode x) s
  outcome := by
    intro real inst laws Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    have checked := r.outcome real x s ready phase latch matched
    exact selectedExtraAt_combine ⟨checked.1, checked.2.2⟩ side

noncomputable def releaseVectorOutcomeRows : List ReleaseOutcomeForm :=
  vectorDecodeReadyForms.map vectorOutcomeRow

end IsaWitness.Chip.GB10
end
