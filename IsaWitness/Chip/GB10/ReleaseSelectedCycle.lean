/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.ReleaseCycleAt
public import Sail.AbstractRealRat
import all IsaWitness.Chip.GB10.CycleEntryNoME
import all IsaWitness.Chip.GB10.CycleInterruptNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The GB10 outcome catalogue supplies the selected decoder for the standard
cycle proof, including the debug-off frame at the fetched word's decode latch. -/
theorem gb10_release_selected_cycle_debugOff (rows : List ReleaseOutcomeForm)
    {real : Type} [SailReal real] [SailReal.Laws real] {P Extra : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ s w fetched t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → gb10ReleaseOutcomeSelected (real := real) rows Extra t)
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (profile : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    LatchedCycleInvAt (real := real) P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
      (gb10ReleaseOutcomeSelected (real := real) rows Extra) ∧
      NoSErrorStep (real := real) P ∧
      ∀ s fetched t word, P s →
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched →
        userMid .__A64 word fetched = .ok () t →
        Debug.Off t ∧ gb10ReleaseOutcomeSelected (real := real) rows Extra t ∧
          Register.«__ThisInstr».get t.regs = word := by
  refine releaseSelectedCycle prefetch enter noInterrupt preparedPrefix address fetchExtra
    midExtra selected (fun t live picked latch => gb10_release_selected_outcome t live.1 latch picked)
    pmuExtra ?_ ?_ ?_
  · intro t live
    obtain ⟨f, user, matched⟩ := profile t live
    exact ⟨f, user, synchronousEntryConfig f t user matched⟩
  · intro t live
    obtain ⟨f, user, matched⟩ := profile t live
    exact interruptEntryConfig f t user matched
  · intro s start
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    exact ⟨c, config, normal, fetchBacking_for_entry s c backed⟩

/-- The checked selected decoder supplies both the cycle frame and the full
cycle SError exclusion for the same lawful real instance, with the program's
latch and read-backing obligations. -/
theorem gb10_release_selected_cycle (rows : List ReleaseOutcomeForm)
    {real : Type} [SailReal real] [SailReal.Laws real] {P Extra : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ s w fetched t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → gb10ReleaseOutcomeSelected (real := real) rows Extra t)
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (profile : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    LatchedCycleInvAt (real := real) P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
      (gb10ReleaseOutcomeSelected (real := real) rows Extra) ∧
      NoSErrorStep (real := real) P := by
  have cycle := gb10_release_selected_cycle_debugOff (real := real) rows prefetch enter noInterrupt
    preparedPrefix address fetchExtra midExtra selected pmuExtra profile fetchMem
  exact ⟨cycle.1, cycle.2.1⟩

/-- The standard rational implementation satisfies the release's real-arithmetic
scope. The cycle theorem itself remains parametric in the lawful instance. -/
theorem gb10_release_real_scope_inhabited : SailReal.Laws Rat := inferInstance

end IsaWitness.Chip.GB10
end
