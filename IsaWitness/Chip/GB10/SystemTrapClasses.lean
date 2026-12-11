/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
import all IsaWitness.Chip.GB10.FpEntryLiveness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The shared GB10 entry producer completes all three selected system-register trap classes. -/
theorem gb10_systemTrapClasses_taken (target : BitVec 2) (ec : Int) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (el2 : target = EL2 → (el2Enabled s).1 = true)
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ final, AArch64_SystemAccessTrap target ec s = .error (.User (.Error_ExceptionTaken ())) final := by
  have nonzero : target ≠ EL0 := by rcases level with h | h | h <;> rw [h] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : haveEL s.regs target = true := by
    rcases level with h | h | h <;> rw [h] <;> simp [haveEL, EL0, EL1, EL2, EL3, has2, has3]
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    systemTrapClasses_handoff target ec s user.el0 nonzero available user.aarch64 user.aa64el0 supported
  have report : EntryLivenessKind record.exceptype := by
    apply (entryLivenessKind_iff _).2
    rcases kind with h | h | h <;> simp [h]
  obtain ⟨final, took⟩ := routedEntry_taken target record s before same user halted quiet encoding matched
    level el2 report noPa
  exact ⟨final, routed.trans took⟩

end IsaWitness.Chip.GB10
end
