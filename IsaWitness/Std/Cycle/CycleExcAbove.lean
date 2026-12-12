/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.CycleExcAboveDefs
import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogueLevel
import all IsaWitness.Std.Cycle.OutcomeDefs

/-! # Lane A row A29 (decision 285, proof)

Every arm of `CycleExc` pins the entry state's `PSTATE.EL` to EL1, EL2 or EL3. The interrupt and UNDEFINED arms end
at the entry state; the fetch and program arms then run `userEnd` (`SyncEnd`), which keeps `PSTATE.EL`
(`userEnd_preservesEL`). The EL0 start is not even needed. -/

public section

namespace IsaWitness.Std.Cycle

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

private theorem ne_zero_of_level {e : BitVec 2} (h : e = 1#2 ∨ e = 2#2 ∨ e = 3#2) : e ≠ 0#2 := by
  rcases h with rfl | rfl | rfl <;> decide

/-- `SyncEnd` keeps the exception level of the entry state. -/
theorem syncEnd_EL {tE t : State} (h : SyncEnd tE t) : t.regs.PSTATE.EL = tE.regs.PSTATE.EL := by
  unfold SyncEnd at h
  have := userEnd_preservesEL tE
  rw [h.1] at this
  exact this

theorem cycleExcAboveEL0 : CycleExcAboveEL0 := by
  intro real _ inv s t cls h _
  unfold CycleExc at h
  rcases h with ⟨_, hI⟩ | h
  · unfold InterruptOutcome at hI
    obtain ⟨el, _, _, _, hel, _, hEL, _⟩ := hI
    rw [hEL]; exact ne_zero_of_level hel
  · cases h with
    | fetch _ _ tE _ _ _ hout hend =>
      unfold ExceptionOutcomeFrom at hout
      obtain ⟨el, _, _, _, hel, _, hEL, _⟩ := hout
      rw [syncEnd_EL hend, hEL]; exact ne_zero_of_level hel
    | taken _ _ _ _ tE _ _ _ _ _ _ _ hout hend =>
      unfold ExceptionOutcomeTaken at hout
      obtain ⟨el, _, _, _, hel, _, hEL, _⟩ := hout
      rw [syncEnd_EL hend, hEL]; exact ne_zero_of_level hel
    | undefined _ _ _ _ _ _ _ _ _ _ _ _ _ _ hout =>
      unfold ExceptionOutcomeFrom at hout
      obtain ⟨el, _, _, _, hel, _, hEL, _⟩ := hout
      rw [hEL]; exact ne_zero_of_level hel

end IsaWitness.Std.Cycle
