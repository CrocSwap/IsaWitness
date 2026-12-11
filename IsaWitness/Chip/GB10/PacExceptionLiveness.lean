/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacEntry

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem pac_report_taken (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (target : BitVec 2) (ctx : Iesb.EntryCtx target before) (record : ExceptionRecord)
    (kind : EntryLivenessKind record.exceptype) (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) final := by
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have latch : ThisInstrA64 before.regs := same.1 ▸ encoding
  have recordReady := EntryLivenessRecord.intro (r := before.regs) kind (fun _ => latch.not_t16) noPa
  exact takeException_el0_taken target record s.regs._PC 0 before ctx beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched) recordReady

/-- A model PAC authentication failure takes the actual GB10 exception entry. -/
theorem gb10_pacFail_taken (syndrome : BitVec 2) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_PACFailException syndrome s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ := pacFail_handoff syndrome s user
  have ctx := branchTargetEntry_ctx_of_halted s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
  have report : EntryLivenessKind record.exceptype := by simp [entryLivenessKind_iff, kind]
  obtain ⟨final, took⟩ := pac_report_taken s before same user quiet encoding matched _ ctx record report noPa
  exact ⟨final, routed.trans took⟩

/-- The model's PAC-use trap takes entry at the exact enabled higher target. -/
theorem gb10_pacTrap_taken (target : BitVec 2) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (nonzero : target ≠ EL0) (available : haveEL s.regs target = true)
    (el2 : target = EL2 → (el2Enabled s).1 = true) :
    ∃ final, TrapPACUse target s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ := pacTrap_handoff target s user.el0 nonzero available
  have ctx := exceptionEntry_ctx_of_available s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target nonzero available el2
  have report : EntryLivenessKind record.exceptype := by simp [entryLivenessKind_iff, kind]
  obtain ⟨final, took⟩ := pac_report_taken s before same user quiet encoding matched target ctx record report noPa
  exact ⟨final, routed.trans took⟩

end IsaWitness.Chip.GB10
end
