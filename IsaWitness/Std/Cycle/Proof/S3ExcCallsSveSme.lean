/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme.Defs
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme.Defs
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.EntryLivenessSveSmeKinds
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
public import IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx

/-!
# S3 Widened `takeException` Transport (including SVE & SME Access Traps)

Per boss directive `650e`: widens `EntryLivenessKind` and `takeException_call_from_s`
generically to `Exception_SVEAccessTrap` and `Exception_SMEAccessTrap` (leaving the signed
`el ∈ {1#2, 2#2}` bound untouched).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

theorem entryLivenessKindExt_iff (kind : Exception) :
    EntryLivenessKindExt kind ↔
      EntryLivenessKind kind ∨ kind = .Exception_SVEAccessTrap ∨ kind = .Exception_SMEAccessTrap ∨ kind = .Exception_LDST64BTrap :=
  Iff.rfl

/-- Direct `AArch64_TakeException` receipt (`s` → `t`) + `_EDSCR` preservation widened to
`EntryLivenessKindExt` (including `Exception_SVEAccessTrap` and `Exception_SMEAccessTrap`). -/
theorem takeException_call_from_s_ext (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true))
    (hKindL : EntryLivenessKindExt rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false) :
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  rcases hKindL with hBase | hSveSme
  · exact takeException_call_from_s el rec ret off s hExec hSync hEnc hTarget hBase hNoPa hNoFar
  · have hLevels : el = 1#2 ∨ el = 2#2 := by
      rcases hTarget with rfl | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
      intro h2; rcases hTarget with h1 | ⟨_, hOn⟩
      · rw [h1] at h2; cases h2
      · exact hOn
    have hCtx : Iesb.EntryCtx el s :=
      exceptionEntry_ctx_of_halted s s (same_refl' s) hExec.1.user (haltedAt_of_off hExec.1.off)
        hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
    have hQuiet : CatchQuiet s := catchQuiet_of_off s s hExec.1.off (same_refl' s)
    obtain ⟨t, hTaken⟩ :=
      takeException_el0_taken_sveSme el rec ret off s hCtx hQuiet hExec.1.user.el0 hSync.1 hEnc hSveSme hNoPa
    have hObs := (Iesb.takeException_observed el rec ret off s hCtx hQuiet).2
      (.Error_ExceptionTaken ()) t hTaken
    have hRec := hObs.2
    have hEp : CycleEpilogueReady t :=
      entry_epilogue_of_exec hExec hRec hLevels (fun h2 =>
        ⟨(el2Enabled s).2, by rw [el2Enabled_run, hEl2 h2]⟩)
    have hEdscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs :=
      takeException_preserves_edscr el hCtx.el_ne0 rec ret off s t hCtx hQuiet hTaken
    have hElT : t.regs.PSTATE.EL = el := by
      obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
      simp only [hps, entryPState, apply_ite ProcState.EL, ite_self]
    have hOut : ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t :=
      (exceptionOutcome_iff _ _ _).2
        ⟨el, rec, ret, off, hLevels, rfl, hElT, hRec, fun hw => by rw [hNoFar] at hw; cases hw⟩
    exact ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩

/-- Non-vacuous satisfiability witness for `takeException_call_from_s_ext` on both
`Exception_SVEAccessTrap` and `Exception_SMEAccessTrap`. -/
theorem s3_excCallsSveSme_sat :
    ∃ s : State,
      CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧
      s.regs.__ThisInstrEnc ≠ .__T16 ∧
      EntryLivenessKindExt .Exception_SVEAccessTrap ∧
      EntryLivenessKindExt .Exception_SMEAccessTrap ∧
      EntryLivenessKindExt .Exception_LDST64BTrap := by
  obtain ⟨s, hE, hS, _, hEnc⟩ := s3_excCallsTransport_sat
  exact ⟨s, hE, hS, hEnc, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩


end IsaWitness.Std.Cycle.Proof
end
