/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleEntryNoME
public import IsaWitness.Std.UserView.Cycle.Internal.LatchedCycleInv

import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Supply the GB10 release cycle's fetch-fault and Undefined epilogues.
The program supplies its release restrictions and the selected decoder frame. -/
theorem gb10_release_latched_cycleInv {P Extra Selected : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ pc s w fetched t, P s →
      (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → Selected t)
    (decode : ∀ (real : Type) [SailReal real] t, CycleExecReady t ∧ Extra t →
      Selected t → ThisInstrA64 t.regs →
      CycleOutcomeReady (fun u => CycleExecReady u ∧ Extra u) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit) t))
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (profile : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    LatchedCycleInv P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected := by
  refine concrete_latched_cycleInv prefetch enter noInterrupt preparedPrefix address fetchExtra
    ?_ midExtra selected decode pmuExtra ?_
  · intro s start absent
    have base := prefetch s start
    have phase := prefetch_to_exec base
    obtain ⟨_, scope⟩ := (cyclePreFetchReady_iff s).1 base
    obtain ⟨f, user, matched⟩ := profile s ⟨phase, enter s start⟩
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    obtain ⟨t, taken, epilogue⟩ := gb10_fetch_fault_outcome f s c phase user matched scope config normal backed absent
    simpa only [taken, CycleOutcomeReady, IsExceptionTaken, ite_true] using epilogue
  · intro s ready
    obtain ⟨f, user, matched⟩ := profile s ready
    exact gb10_undefined_epilogue_ready f s ready.1 user matched


end IsaWitness.Chip.GB10
end
