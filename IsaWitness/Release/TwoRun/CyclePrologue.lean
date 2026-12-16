/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle

/-!
# `Release.TwoRun.CyclePrologue`: pairing the cycle prologue (C6 piece 1, D1678)

The cycle under `Debug.Off` is `cycleDraws; TakePendingInterrupts req; resetCheck; userBody`.
This module pairs the prologue, one step at a time, on the state-invariant layer (`SLab`):
* `cycleDraws_spair`: from every `SLow S` pair both runs draw the same request (`Eq`), emit
  nothing and keep their states, so they end `SLow S`. It uses only the public choice state
  (`Low.choice`, claim condition `CC-TR-UNKNOWN`), through the single-run `cycleDraws_run`.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run)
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

end IsaWitness.Release.TwoRun
