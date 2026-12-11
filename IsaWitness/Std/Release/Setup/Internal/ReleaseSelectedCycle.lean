/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
public import IsaWitness.Std.UserView.Cycle.Internal.LatchedCycleAt
import all IsaWitness.Std.UserView.Cycle.Internal.LatchedCycleAt

import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- Supply the release cycle's fetch-fault and Undefined epilogues.
The program supplies its release restrictions and the selected decoder frame. -/
theorem releaseLatchedCycleInvFor {P Extra Selected Decode : State → Prop}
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
    (profile : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ CycleSynchronousEntryConfig t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      FetchPhysicalBacking s c) :
    LatchedCycleInvFor P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected Decode := by
  refine concrete_latched_cycleInvFor prefetch enter noInterrupt preparedPrefix address fetchExtra
    ?_ midExtra selected decode pmuExtra ?_
  · intro s start absent
    have base := prefetch s start
    have phase := prefetch_to_exec base
    obtain ⟨_, scope⟩ := (cyclePreFetchReady_iff s).1 base
    obtain ⟨_, _, configured⟩ := profile s ⟨phase, enter s start⟩
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    obtain ⟨t, taken, epilogue⟩ := cycleFetch_fault_outcome s c phase configured scope config normal backed absent
    simpa only [taken, CycleOutcomeReady, IsExceptionTaken, ite_true] using epilogue
  · intro s ready
    obtain ⟨f, user, configured⟩ := profile s ready
    exact cycleUndefined_epilogue_ready f s ready.1 user configured

/-- The full cycle excludes SError given exclusion at the actual latched
decoder. The pending poll and release-backed fetch use their exact results. -/
theorem releaseCycleNoSError {real : Type} [SailReal real] {P I Selected : State → Prop}
    (ready : LatchedCycleInvAt (real := real) P I CycleEpilogueReady Selected)
    (phase : ∀ t, I t → CycleExecReady t)
    (profile : ∀ t, I t → ∃ f, UserReady f t ∧ CycleSynchronousEntryConfig t.regs)
    (interrupt : ∀ t, I t → CycleInterruptEntryConfig t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      FetchPhysicalBacking s c)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t) :
    NoSErrorStep (real := real) P := by
  refine cycleTry_noSError_of_selected_decode_at ready ?_ ?_ decode
  · intro req s start
    have live := LatchedCycleInvFor.entry ((latchedCycleInvAt_iff (real := real) P I CycleEpilogueReady Selected).1 ready) start
    obtain ⟨t, normal | taken⟩ := cyclePendingInterrupt_outcome s req (phase s live) (interrupt s live)
    · exact avoidsSErrorOfOk normal
    · intro b after thrown
      rw [taken] at thrown
      cases thrown
  · intro s start scope absent
    have live := LatchedCycleInvFor.entry ((latchedCycleInvAt_iff (real := real) P I CycleEpilogueReady Selected).1 ready) start
    obtain ⟨_, _, configured⟩ := profile s live
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    obtain ⟨t, taken, _⟩ := cycleFetch_fault_outcome s c
      (phase s live) configured scope config normal backed absent
    intro b after thrown
    rw [taken] at thrown
    cases thrown


/-- The actual fetched word reaches its selected decoder with the debug hooks off. -/
theorem selectedDecoder_debugOff {real : Type} [SailReal real] {P I E Selected : State → Prop}
    (inv : LatchedCycleInvAt (real := real) P I E Selected)
    {s fetched t : State} {word : BitVec 32}
    (start : P s)
    (fetchedWord : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched)
    (setup : userMid .__A64 word fetched = .ok () t) :
    Debug.Off t ∧ Selected t ∧ Register.«__ThisInstr».get t.regs = word := by
  have frames := LatchedCycleInvFor.toS inv
  have fetch := frames.fetchK s.regs._PC s start
  rw [fetchedWord] at fetch
  have fetchedReady := cycleOutcomeReady_ok_iff.1 fetch
  have ready := frames.midK .__A64 word fetched fetchedReady
  rw [setup] at ready
  change I t at ready
  exact ⟨frames.off t ready, frames.selected s word fetched t start fetchedWord setup,
    (userMid_instruction_of_ok word setup).2⟩

/-- The standard selected cycle keeps its debug-off frame and excludes SError.
The program supplies its invariant and the outcomes of the selected decoder at the latch. -/
theorem releaseSelectedCycle {real : Type} [SailReal real] {P Extra Selected : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ s w fetched t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → Selected t)
    (decoder : ∀ t, CycleExecReady t ∧ Extra t → Selected t → ThisInstrA64 t.regs →
      let action := (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit)
      AvoidsSErrorAt action t ∧ CycleOutcomeReady (fun u => CycleExecReady u ∧ Extra u) CycleEpilogueReady (action t))
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (synchronous : ∀ t, CycleExecReady t ∧ Extra t → ∃ f, UserReady f t ∧ CycleSynchronousEntryConfig t.regs)
    (interrupt : ∀ t, CycleExecReady t ∧ Extra t → CycleInterruptEntryConfig t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      FetchPhysicalBacking s c) :
    LatchedCycleInvAt (real := real) P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected ∧
      NoSErrorStep (real := real) P ∧
      ∀ s fetched t word, P s →
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched →
        userMid .__A64 word fetched = .ok () t →
        Debug.Off t ∧ Selected t ∧ Register.«__ThisInstr».get t.regs = word := by
  have inv : LatchedCycleInvAt (real := real) P (fun t => CycleExecReady t ∧ Extra t)
      CycleEpilogueReady Selected :=
    (latchedCycleInvAt_iff _ _ _ _).2 <|
      releaseLatchedCycleInvFor prefetch enter noInterrupt preparedPrefix address fetchExtra midExtra
        selected (fun t live picked latch => (decoder t live picked latch).2) pmuExtra synchronous fetchMem
  exact ⟨inv,
    releaseCycleNoSError inv (fun _ live => live.1) synchronous interrupt fetchMem
      (fun t live picked latch => (decoder t live picked latch).1),
    fun _ _ _ _ start fetched setup => selectedDecoder_debugOff inv start fetched setup⟩

end IsaWitness.Std.UserView
end
