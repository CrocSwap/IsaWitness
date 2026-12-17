/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CT0VL

/-!
# `Release.TwoRun.CycleRestOf`: `hrest` from a user cycle (D2122 T6 (2d))

`cycleRest_of_userCycle`: a user cycle from `s` (`UserCycle`, as `CardCore.progress_of_code` gives
it) is the S3 run from `seeReset s` with the rest of an `.instr` cycle; `__TopLevel` is a function
of the state, so every normal run from `seeReset s` ends at that cycle's end, with `CycleRest`.
This is the `hrest` premise of `lockstepV_of_top` / `ct0V_chain_RL` at `seeReset s`. Not a CT0
claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- **`hrest` from a user cycle.** -/
theorem cycleRest_of_userCycle {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t t' : State} (h : UserCycle real inv s t)
    (hr : (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t') :
    CycleRest real inv (seeReset s) t' := by
  obtain ⟨hrun, hout, hexc, hel⟩ := h
  rw [hrun] at hr
  cases hr
  exact ⟨hout, hexc, hel⟩

end IsaWitness.Release.TwoRun
