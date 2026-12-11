/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.HintDecodeOutcome
public import IsaWitness.Chip.GB10.PacHintPhase
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private def hintOutcomeRow {F : Type} (form : Form) (encode : F → BitVec 32)
    (proof : ∀ (real : Type) [SailReal real] (x : F) (s : State),
      UserReady form s → CycleExecReady s → ThisInstrA64 s.regs →
      VheWitnessShape s → vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) →
      let act := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
      AvoidsSErrorAt act s ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady (act s)) :
    ReleaseOutcomeForm where
  form := form
  fields := F
  encode := encode
  side := fun real _ Extra x s => VheWitnessShape s ∧
    vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧ SelectedExtraAt (real := real) Extra (encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch _ word side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (proof real x s ready phase latch side.1 side.2.1) side.2.2

noncomputable def releaseHintOutcomeRows : List ReleaseOutcomeForm := [
  hintOutcomeRow Hint.form Hint.encode @gb10_hint_selected,
  hintOutcomeRow Autia.form Autia.encode (fun real _ x s ready phase latch shape t1sz =>
    let r := gb10_autia_outcome (real := real) x s ready phase latch shape t1sz
    ⟨r.1, r.2.2⟩),
  hintOutcomeRow Autib.form Autib.encode (fun real _ x s ready phase latch shape t1sz =>
    let r := gb10_autib_outcome (real := real) x s ready phase latch shape t1sz
    ⟨r.1, r.2.2⟩)
]

end IsaWitness.Chip.GB10
end
