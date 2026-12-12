/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SvcExactRun
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietSvc
import all IsaWitness.Std.Release.Premises.SvcExactRun
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# The SVC run keeps the user registers on every untaken exit (pipeline A40 SvcCycleLift, burn-5)

`svc_run_agree`: the SVC program from a state agreeing with the pre-decode state `sX` on the projected locations
(`ExecInvP svcFp sX`) ends in `SvcEnd sX` on a taken exit, and on any other exit (normal end or untaken error) at
a state with `ExecW sX` that still agrees with `sX` on `userLocs`. The calls (BTI, the EL2 SVC trap, the
supervisor call) never fail untaken, and the program writes no projected location (`svc_viewQuietP`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- The weak invariant of the SVC run: `ExecW sX` and agreement with `sX` on the projected locations. -/
@[expose] def SvcWeak (sX t : State) : Prop := ExecW sX t ∧ Agree userLocs sX.regs t.regs

private theorem runOK2_taken {Is Iw : State → Prop} {sX tE : State} (h : SvcEnd sX tE) :
    RunOK2 Is Iw (SvcEnd sX)
      (.error (.User (.Error_ExceptionTaken ())) tE : EStateM.Result (Sail.Error exception) State Unit) :=
  (runOK2_user (.Error_ExceptionTaken ()) tE).2
    ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using h⟩

theorem svc_calls_agree {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    ∀ {α : Type} (c : Call α) (u : State),
      c.kind ∈ [CallKind.checkSupervisorTrap, .callSupervisor, .branchTargetException] →
      ExecInvP svcFp sX u → True → RunOK2 (ExecInvP svcFp sX) (SvcWeak sX) (SvcEnd sX) ((c.run : SailM α) u) := by
  intro α c u hk hP _
  have hI := hP.1
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  cases c with
  | exc e =>
    cases e with
    | callSupervisor imm =>
      obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, hOut, hEdscr⟩ :=
        callSupervisor_call_from_s imm u hEW.1 hEW.2.1.1 hEW.2.1.2
      obtain ⟨tE', _, hrun', _, _, _, _, hv⟩ := callSupervisor_call_takenElrV imm u hEW.1 hEW.2.1.1 hEW.2.1.2
      obtain ⟨-, rfl⟩ := EStateM.Result.error.inj (hrun.symm.trans hrun')
      show RunOK2 _ _ _ (AArch64_CallSupervisor imm u)
      rw [hrun]
      exact runOK2_taken (svcEnd_of_entry ha64 hI hel 4#64 (Or.inr rfl) hEp hNoFar hRec hOut hEdscr hv)
    | branchTargetException va =>
      obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, hOut, hEdscr, hv⟩ :=
        branchTargetException_call_from_sV va u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hI)
      show RunOK2 _ _ _ (AArch64_BranchTargetException va u)
      rw [hrun]
      refine runOK2_taken (svcEnd_of_entry ha64 hI hel 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv)
      rw [BitVec.add_zero]; exact hRec
    | checkSupervisorTrap imm =>
      show RunOK2 _ _ _ (AArch64_CheckForSVCTrap imm u)
      rcases checkSupervisorTrap_call_from_sV imm u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hI) with
        ⟨t, hrun, hSame, _⟩ | ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, hOut, hEdscr, hv⟩
      · rw [hrun]
        exact (runOK2_ok () t).2 ⟨execInvW_same hSame.1 hSame.2.1 hSame.2.2.1 hI, by rw [hSame.1]; exact hP.2⟩
      · rw [hrun]
        refine runOK2_taken (svcEnd_of_entry ha64 hI (Or.inr rfl) 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv)
        rw [BitVec.add_zero]; exact hRec
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

/-- **The SVC run with the projected registers kept on every untaken exit.** -/
theorem svc_run_agree (real : Type) [SailReal real] {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (c : Case Forms.System.Svc.spec.Fields) (hc : c ∈ Forms.System.Svc.spec.cases) (x : Forms.System.Svc.spec.Fields)
    (hCh : (c.prog real x).DrawsSafe) {sExec : State} (hStart : ExecInvP svcFp sX sExec) :
    RunOK (SvcWeak sX) (SvcEnd sX) ((c.prog real x).run sExec) :=
  prog_runOK_quiet_args (Is := ExecInvP svcFp sX) (Iw := SvcWeak sX)
    (R := Exception.Iesb.entryReadLocs ++ userLocs) (Q := fun _ _ => True)
    (fun _ h => ⟨h.1.1.1, h.2⟩)
    (fun g fp hfp hd fr s hs =>
      ⟨execInvW_set svcFp (S3CensusFpCore.pairwise_disj_of (by decide +kernel)) g fp
        (fun l hl => (by decide +kernel : ∀ l ∈ _, l ∈ svcFp) l (hfp l hl))
        (fun l hl => (by decide +kernel : ∀ l ∈ _, l ∈ s3DataLocs) l (hfp l hl))
        (fun r hr => hd r (List.mem_append_left _ hr)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun r hr => hd r (List.mem_append_right _ hr)) s.regs k hk)⟩)
    (fun g fp hfp fr s hs => by
      refine ⟨execW_set g fp (fun l hl => (by decide +kernel : ∀ l ∈ _, l ∈ s3DataLocs) l (hfp l hl)) fr s hs.1, ?_⟩
      refine fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk) (agree_of_disjointP (fr s) ?_ s.regs k hk)
      intro r hr l hl
      exact (by decide +kernel : ∀ r ∈ userLocs, ∀ l ∈ _, UserView.LocAlg.overlap r l = false) r hr l (hfp l hl))
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun _ _ hr hm ht h => ⟨execW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (svc_calls_agree ha64) (fun _ _ h _ => by cases h) (c.prog real x)
    (svc_viewQuietP c hc real x) (svc_writes_see c hc real x)
    (Forms.System.Svc.witness.effects.calls_ok c hc real x) (svc_raises_nil c hc real x) hCh
    (fun _ => True) (callArgs_true _ _) sExec hStart trivial

end

end IsaWitness.Std.Release
