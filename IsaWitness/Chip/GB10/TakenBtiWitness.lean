/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.EntryWitnessQueries
public import IsaWitness.Chip.GB10.BtiLiveness
import IsaWitness.Chip.GB10.OffWitness
public import IsaWitness.Std.Model.EndOfDecode

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

private noncomputable def guardedEntry : State :=
  let s := vheWitness (-1)
  let registers := Register.InGuardedPage.set true (Register.BTypeCompatible.set false s.regs)
  {s with regs := Register.PSTATE.set {s.regs.PSTATE with BTYPE := 1#2} registers}

/-- The actual end-of-decode check takes a branch-target exception on the
guarded GB10 fixture. The fixture uses the measured VHE configuration. -/
theorem gb10_taken_bti :
    ∃ s after, s.regs.PSTATE.EL = 0#2 ∧ featureAt s.regs .FEAT_BTI = true ∧ btiFault s = true ∧
      __ArmCertEndOfDecode () s = .error (.User (.Error_ExceptionTaken ())) after := by
  have user : Debug.UserCtx guardedEntry :=
    ⟨rfl, rfl, vheWitness_userCtx.noAArch32Above, vheWitness_userCtx.securityEncoding, rfl,
      vheWitness_userCtx.pmuCounters⟩
  have matched : MatchesChipFull gb10 guardedEntry.regs := (vheWitnessMatches (-1)).full
  obtain ⟨final, taken⟩ := gb10_branchTargetException_taken (pcBits guardedEntry) guardedEntry user
    rfl rfl (UserView.thisInstrA64_iff.2 rfl) matched
  refine ⟨guardedEntry, final, rfl, rfl, rfl, ?_⟩
  rw [eod_on_btc _ rfl rfl rfl, btc_run _ rfl rfl rfl]
  have fault : btiFault guardedEntry = true := rfl
  simp only [fault, ↓reduceIte, bteAt_run, taken]

end IsaWitness.Chip.GB10
end
