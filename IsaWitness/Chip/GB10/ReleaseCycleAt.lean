/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleEntryNoME
public import IsaWitness.Chip.GB10.CycleInterruptNoME
public import IsaWitness.Std.Release.Setup.Internal.ReleaseSelectedCycle
import all IsaWitness.Chip.GB10.CycleEntryNoME
import all IsaWitness.Chip.GB10.CycleInterruptNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Supply the GB10 release cycle's fetch-fault and Undefined epilogues.
The program supplies its release restrictions and the selected decoder frame. -/
theorem gb10_release_latched_cycleInvFor {P Extra Selected Decode : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ s w fetched t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → Selected t)
    (decode : ∀ t, CycleExecReady t ∧ Extra t → Selected t → ThisInstrA64 t.regs → Decode t)
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (profile : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c) :
    LatchedCycleInvFor P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected Decode := by
  apply releaseLatchedCycleInvFor prefetch enter noInterrupt preparedPrefix address fetchExtra
    midExtra selected decode pmuExtra
  · intro t live
    obtain ⟨f, user, matched⟩ := profile t live
    exact ⟨f, user, synchronousEntryConfig f t user matched⟩
  · intro s start
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    exact ⟨c, config, normal, fetchBacking_for_entry s c backed⟩

/-- The full GB10 cycle excludes SError given exclusion at the actual latched
decoder. The pending poll and release-backed fetch use their exact results. -/
theorem gb10_release_noSError_of_selected_decoder_at {real : Type} [SailReal real] {P I Selected : State → Prop}
    (ready : LatchedCycleInvAt (real := real) P I CycleEpilogueReady Selected)
    (phase : ∀ t, I t → CycleExecReady t)
    (profile : ∀ t, I t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t) :
    NoSErrorStep (real := real) P := by
  refine releaseCycleNoSError ready phase ?_ ?_ ?_ decode
  · intro t live
    obtain ⟨f, user, matched⟩ := profile t live
    exact ⟨f, user, synchronousEntryConfig f t user matched⟩
  · intro t live
    obtain ⟨f, user, matched⟩ := profile t live
    exact interruptEntryConfig f t user matched
  · intro s start
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    exact ⟨c, config, normal, fetchBacking_for_entry s c backed⟩

end IsaWitness.Chip.GB10
end
