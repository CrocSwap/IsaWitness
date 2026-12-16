/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle

/-!
# `Release.TwoRun.CyclePrologue`: pairing the cycle prologue (C6 piece 1, D1678)

The cycle under `Debug.Off` is `cycleDraws; TakePendingInterrupts req; resetCheck; userBody`: the
split of `__TopLevel` is `Cycle.Proof.S3V2.Top.topLevel_of_body` (no interrupt taken) and
`UserView.topLevel_userBody` (ModelIface `CycleUsable`), whose first step is the `cycleDraws` paired
here.
This module pairs the prologue, one step at a time, on the state-invariant layer (`SLab`):
* `cycleDraws_spair`: from every `SLow S` pair both runs draw the same request (`Eq`), emit
  nothing and keep their states, so they end `SLow S`. It uses only the public choice state
  (`Low.choice`, claim condition `CC-TR-UNKNOWN`), through the single-run `cycleDraws_run`.
* `resetCheck_spair`: when the state invariant gives `BttNotReset` (as `StepReady` does), both runs
  return `()`, emit nothing and keep their states (single run: `resetCheck_run`).
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle (resetCheck)
open IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run resetCheck_run)
set_option autoImplicit false

/-- `cycleDraws` pairs with itself from every `SLow S` pair: equal requests, no events, `SLow S`
kept. -/
theorem cycleDraws_spair [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    {er : Event → Event} {S Se : SLab} :
    SPairM er S Se S Eq cycleDraws cycleDraws := by
  intro s s' h
  unfold SPairAt
  rw [cycleDraws_run s, cycleDraws_run s']
  exact ⟨by rw [h.1.choice], ⟨[], [], by simp, by simp, rfl⟩, h⟩

/-- `resetCheck` pairs with itself when `S.sinv` gives `BttNotReset`: no events, `SLow S` kept. -/
theorem resetCheck_spair {er : Event → Event} {S Se : SLab}
    (hbtt : ∀ s, S.sinv s → BttNotReset s.regs) :
    SPairM er S Se S Eq resetCheck resetCheck := by
  intro s s' h
  unfold SPairAt
  rw [resetCheck_run s (hbtt s h.2.1), resetCheck_run s' (hbtt s' h.2.2)]
  exact ⟨rfl, ⟨[], [], by simp, by simp, rfl⟩, h⟩

end IsaWitness.Release.TwoRun
