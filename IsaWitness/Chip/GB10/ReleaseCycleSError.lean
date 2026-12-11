/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleEntryNoME
public import IsaWitness.Chip.GB10.CycleInterruptNoME
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSErrorHandler
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The full GB10 cycle excludes SError given exclusion at the actual latched
decoder. The pending poll and release-backed fetch use their exact results. -/
theorem gb10_release_noSError_of_selected_decoder {real : Type} [SailReal real] {P I Selected : State → Prop}
    (ready : LatchedCycleInv P I CycleEpilogueReady Selected)
    (phase : ∀ t, I t → CycleExecReady t)
    (profile : ∀ t, I t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t) :
    NoSErrorStep (real := real) P := by
  refine cycleTry_noSError_of_selected_decode ready ?_ ?_ decode
  · intro req s start
    have live := ready.entry start
    obtain ⟨f, user, matched⟩ := profile s live
    obtain ⟨t, normal | taken⟩ := gb10_pending_interrupt_outcome f s req (phase s live) user matched
    · exact avoidsSErrorOfOk normal
    · intro b after thrown
      rw [taken] at thrown
      cases thrown
  · intro s start scope absent
    have live := ready.entry start
    obtain ⟨f, user, matched⟩ := profile s live
    obtain ⟨c, config, normal, backed⟩ := fetchMem s start
    obtain ⟨t, taken, _⟩ := gb10_fetch_fault_outcome f s c
      (phase s live) user matched scope config normal backed absent
    intro b after thrown
    rw [taken] at thrown
    cases thrown

theorem gb10_release_noSError_of_latched_decoder {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (phase : ∀ t, I t → CycleExecReady t)
    (profile : ∀ t, I t → ∃ f, UserReady f t ∧ MatchesChipFull gb10 t.regs)
    (fetchMem : ∀ s, P s → ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking gb10 s c)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t) :
    NoSErrorStep (real := real) P :=
  gb10_release_noSError_of_selected_decoder ready.atLatch phase profile fetchMem (fun t live _ => decode t live)

end IsaWitness.Chip.GB10
end
