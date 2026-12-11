/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapEntry

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The system-register trap reports the live instruction and takes its actual
higher-level entry on a matching GB10 state. -/
theorem gb10_systemRegisterTrap_taken (target : BitVec 2) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (nonzero : target ≠ EL0) (available : haveEL s.regs target = true)
    (el2 : target = EL2 → (el2Enabled s).1 = true) :
    ∃ final, AArch64_SystemAccessTrap target 24 s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ := systemTrap_handoff target s user.el0 nonzero available
  have ctx := exceptionEntry_ctx_of_available s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target nonzero available el2
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have latch : ThisInstrA64 before.regs := same.1 ▸ encoding
  have report : EntryLivenessKind record.exceptype := by simp [entryLivenessKind_iff, kind]
  have recordReady := EntryLivenessRecord.intro (r := before.regs) report (fun _ => latch.not_t16) noPa
  obtain ⟨final, took⟩ := takeException_el0_taken target record s.regs._PC 0 before ctx beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched) recordReady
  exact ⟨final, routed.trans took⟩

end IsaWitness.Chip.GB10
end
