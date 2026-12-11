/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.Arch.Translate.Internal.PropsUpd

/-!
# L1 Cycle Layer: Signed S3 Outcome Types (Combined Amendment 2026-12-09)

Exports `ExceptionOutcomeFrom`, `fetchEntryFp`, `SyncEnd`, `resetCheck`, `ReachFetch`,
`ReachExec`, `SyncEntry`, `CycleExc`, `CycleOutcome`, and `S3Conclusion` verbatim from the
signed combined S3 amendment (`66f0aaf9` / `b57f8476`), alongside `IsaWitness.Std.Cycle.ExceptionOutcome`
(re-exported from `Cycle.Defs`).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

theorem exceptionOutcomeFrom_iff (extra : Footprint) (cls : ExceptionClass) (s t : State) :
    ExceptionOutcomeFrom extra cls s t ↔
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int),
        (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
        cls = ExceptionClass.ofException rec.exceptype ∧
        t.regs.PSTATE.EL = el ∧
        Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ extra }
          el rec ret off s t ∧
        (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress) := by
  rfl

theorem interruptOutcome_iff (cls : ExceptionClass) (s t : State) :
    InterruptOutcome cls s t ↔
      ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int),
        (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
        cls = ExceptionClass.ofException rec.exceptype ∧
        t.regs.PSTATE.EL = el ∧
        Exception.Iesb.Receipt { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ interruptEntryFp }
          el rec ret off s t ∧
        (IsaWitness.Std.Exception.reportsFar rec.exceptype = true → t.regs.bank_BitVec_64 (farOf el) = rec.vaddress) := by
  rfl

/-- An entry with the interrupt footprint is an interrupt outcome. -/
theorem interruptOutcome_of_from {cls : ExceptionClass} {s t : State}
    (h : ExceptionOutcomeFrom interruptEntryFp cls s t) : InterruptOutcome cls s t := h

/-- The strict outcome implies the relaxed one (equal memory and tags are `TakenMem`). -/
theorem exceptionOutcomeTaken_of_from {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (h : ExceptionOutcomeFrom extra cls s t) : ExceptionOutcomeTaken extra cls s t := by
  obtain ⟨el, rec, ret, off, hel, hcls, hEL, ⟨q, d, h1, h2, h3, h4, h5, h6, h7, hmem, htag⟩, hfar⟩ := h
  exact ⟨el, rec, ret, off, hel, hcls, hEL, ⟨q, d, h1, h2, h3, h4, h5, h6, h7, ⟨htag, fun a ha => absurd (by rw [hmem]) ha⟩⟩, hfar⟩

theorem fetchEntryFp_eq :
    fetchEntryFp = [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible] := by
  rfl

theorem syncEnd_iff (tE t : State) :
    SyncEnd tE t ↔
      userEnd tE = .ok () t ∧ EndOfInstructionPost tE t ∧
      t.regs.bank_BitVec_64 .FAR_EL1 = tE.regs.bank_BitVec_64 .FAR_EL1 ∧
      t.regs.bank_BitVec_64 .FAR_EL2 = tE.regs.bank_BitVec_64 .FAR_EL2 := by
  rfl

theorem resetCheck_eq :
    resetCheck = (do
      let w ← (( do readReg Register.Branchtypetaken ) : SailM BranchType )
      if ((BEq.beq w BranchType.BranchType_RESET) : Bool)
      then
        (do
          (CheckResetCatch ())
          writeReg Register.Branchtypetaken BranchType.BranchType_UNKNOWN)
      else (pure (()))) := by
  rfl

theorem reachFetch_iff (s s4 : State) (drawn : __InstrEnc × BitVec 32) :
    ReachFetch s s4 drawn ↔
      ∃ req s0 s1 s2 s3,
        cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 ∧
        resetCheck s1 = .ok () s2 ∧ userPrefix s2 = .ok drawn s3 ∧ userFetchAddr s3 = .ok s.regs._PC s4 := by
  rfl

theorem reachExec_iff (s sF sX : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) :
    ReachExec s sF sX drawn w ↔
      ∃ s4, ReachFetch s s4 drawn ∧
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF ∧
        userMid .__A64 w sF = .ok () sX := by
  rfl

theorem classifyAbove_sound (inv : InventoryWitnesses) (see : Int) (w : BitVec 32)
    (d : DecodedForm inv) (h : classifyAbove inv see w = some d) :
    d.witness.spec.encode d.fields = w := by
  unfold classifyAbove at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact Classical.choose_spec (‹FormWitness _›.spec.encode_onto w hm.1 hm.2)
      · cases h

theorem cycleExc_iff (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) (cls : ExceptionClass) :
    CycleExc real inv s t cls ↔
      ((cls = .irq ∨ cls = .fiq ∨ cls = .serror) ∧ InterruptOutcome cls s t) ∨ SyncEntry real inv s t cls := by
  rfl

theorem s3Conclusion_iff (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) :
    S3Conclusion real inv s c acc ↔
      (∀ err t, (__TopLevel (real := real) () : SailM Unit) s ≠ .error err t) ∧
      ∃ t : State,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
        CycleOutcome real inv s t ∧
        ((∃ k lvl, ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
            alt.outcome = .fault k lvl) →
          ∃ cls, CycleExc real inv s t cls ∧
            (cls = .instrAbort ∨ cls = .alignment ∨ cls = .irq ∨ cls = .fiq ∨ cls = .serror)) ∧
        (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  rfl

end IsaWitness.Std.Cycle
end
