/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.ReleaseFetchBacking
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSErrorHandler
public import IsaWitness.Std.UserView.Entry.Internal.InterruptSError

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.Chip
set_option autoImplicit false

/-- The released cycle discharges the fetch and undefined-instruction handler
paths. The remaining SError proof edges are actual A64 decode and interrupt entry. -/
theorem releaseCycle_noSError_of_decoder_and_interrupts {chip : ChipProfile} {real : Type}
    [SailReal real]
    (profile : RamAvoidsModelWindows chip)
    (ready : CycleInv CyclePreFetchReady CycleExecReady CycleEpilogueReady)
    (pending : ∀ req t, CyclePreFetchReady t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (decode : ∀ word t, CycleExecReady t →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) t)
    (fetchMem : ∀ s, CyclePreFetchReady s → ∃ c,
      cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking chip s c)
    (nv2Off : ∀ s, CyclePreFetchReady s → featureAt s.regs .FEAT_NV2 = false) :
    NoSErrorStep (real := real) CyclePreFetchReady := by
  refine cycleTry_noSError_of_phase_cuts ready pending ?_ decode
  intro s state scope _
  obtain ⟨c, config, normal, backed⟩ := fetchMem s state
  obtain ⟨step, _⟩ := (cyclePreFetchReady_iff s).1 state
  exact fetch_noSError_of_releaseBacking s c profile scope config normal backed step.user
    (nv2Off s state) step.btt


/-- For a release profile without TME, the cycle's pending-interrupt hook
is discharged from phase readiness. The remaining code proof is the A64 decode. -/
theorem releaseCycle_noSError_of_latched_decoder {chip : ChipProfile} {real : Type}
    [SailReal real] {P I : State → Prop}
    (profile : RamAvoidsModelWindows chip)
    (ready : CycleInv P I CycleEpilogueReady)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (fetchMem : ∀ s, P s → ∃ c,
      cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking chip s c)
    (nv2Off : ∀ s, P s → featureAt s.regs .FEAT_NV2 = false)
    (tmeOff : ∀ s, P s → featureAt s.regs .FEAT_TME = false) :
    NoSErrorStep (real := real) P := by
  obtain ⟨_, user, _, branch, entry, _⟩ := (cycleInv_iff P I CycleEpilogueReady).1 ready
  refine cycleTry_noSError_of_latched_decode ready ?_ ?_ decode
  · intro req t state
    exact a64PendingInterrupts_noSError req t (user t (entry t state))
      (branch t (entry t state)) (tmeOff t state)
  · intro s state scope _
    obtain ⟨c, config, normal, backed⟩ := fetchMem s state
    have step := entry s state
    exact fetch_noSError_of_releaseBacking s c profile scope config normal backed (user s step)
      (nv2Off s state) (branch s step)

/-- For a release profile without TME, the cycle's pending-interrupt hook
is discharged from phase readiness. The remaining code proof is the A64 decode. -/
theorem releaseCycle_noSError_of_decoder {chip : ChipProfile} {real : Type}
    [SailReal real] {P I : State → Prop}
    (profile : RamAvoidsModelWindows chip)
    (ready : CycleInv P I CycleEpilogueReady)
    (decode : ∀ word t, I t → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) t)
    (fetchMem : ∀ s, P s → ∃ c,
      cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧
      ReleaseFetchBacking chip s c)
    (nv2Off : ∀ s, P s → featureAt s.regs .FEAT_NV2 = false)
    (tmeOff : ∀ s, P s → featureAt s.regs .FEAT_TME = false) :
    NoSErrorStep (real := real) P :=
  releaseCycle_noSError_of_latched_decoder profile ready (fun t phase _ => decode _ t phase)
    fetchMem nv2Off tmeOff



end IsaWitness.Chip
end
