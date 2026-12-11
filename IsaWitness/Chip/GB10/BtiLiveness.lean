/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.EntryLivenessProfile
public import IsaWitness.Chip.GB10.MemoryControls
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem matchesChipFull_setSEE (s : State) (see : Int)
    (matched : MatchesChipFull gb10 s.regs) :
    MatchesChipFull gb10 (Register.SEE.set see s.regs) := by
  exact matched

private theorem branchTargetLivenessRecord {r : Regs} {record : ExceptionRecord}
    (kind : record.exceptype = .Exception_BranchTarget)
    (noPa : record.pavalid = false) (encoding : ThisInstrA64 r) :
    EntryLivenessRecord r record :=
  EntryLivenessRecord.intro ((entryLivenessKind_iff _).2
    (.inl (.inr (.inr (.inr (.inr (.inl kind))))))) (fun _ => encoding.not_t16) noPa

/-- On a matching GB10 state, the model's routed branch-target action reaches
the architectural exception-taken result. -/
theorem gb10_branchTargetException_taken (va : BitVec 52) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ after, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) after := by
  refine branchTargetException_taken_of_report va s user halted quiet
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched) ?_
  dsimp only
  intro before same record kind _ noPa ctx catchQuiet
  exact takeException_el0_taken _ record s.regs._PC 0 before ctx catchQuiet (same.1 ▸ user.el0)
    (same.1 ▸ entryLivenessConfig_of_matches matched)
    (branchTargetLivenessRecord kind noPa (same.1 ▸ encoding))

/-- The actual A64 decode prefix provides all inputs to ordinary GB10
exception entry when the fetched instruction trips the BTI guard. -/
theorem gb10_takenBtiEdge_of_matches {form : Form} (sites : List Nat) (s : State)
    (ready : UserReady form s) (debug : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    TakenBtiEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have configured : EntryLivenessConfig after.regs := by
    rw [regs]
    exact entryLivenessConfig_of_matches (matchesChipFull_setSEE s form.seeIndex matched)
  have el0 : after.regs.PSTATE.EL = EL0 := by rw [regs]; exact ready.el0
  refine takenBtiEdge_of_profileReport sites s ready debug encoding
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme)
    (gb10_no_tme matched) ?_
  dsimp only
  intro before same record kind noPa ctx quiet latch
  exact takeException_el0_taken _ record after.regs._PC 0 before ctx quiet
    (same.1 ▸ el0) (same.1 ▸ configured) (branchTargetLivenessRecord kind noPa latch)

end IsaWitness.Chip.GB10
end
