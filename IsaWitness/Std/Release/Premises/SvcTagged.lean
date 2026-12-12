/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SvcRunAgree
public import IsaWitness.Std.Release.Premises.SvcHost
public import IsaWitness.Std.Release.Premises.SvcSyncEndEsr
public import IsaWitness.Std.Cycle.Proof.EntryEsrClass
public import IsaWitness.Std.Cycle.Proof.SvcTrapHost
import all IsaWitness.Std.Release.Premises.SvcExactRun
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Tagged SVC end (burn-5, pipeline A40 tagged SvcCycleLift)

`SvcEndT sX tE`: `SvcEnd` with the rewind `k` tagged by the entry syndrome class of the final state `t`:
`k = 4` gives class 21 (`0x15`), and at the host configuration (`SvcHost sX`) class 21 gives `k = 4`.
Branches: the supervisor call (`k = 4`, class `0x15`), the BTI exception (`k = 0`, class `0x0D`), and the EL2
SVC trap (`k = 0`, class `0x15`, impossible at the host configuration: `checkSupervisorTrap_host_not_taken`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- The rewind tag: `k = 4` exactly for class 21, the converse at the host configuration. -/
@[expose] def SvcTag (sX t : State) (k : BitVec 64) : Prop :=
  (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21) ∧
  (SvcHost sX → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 → k = 4#64)

/-- `SvcEnd` with the tagged rewind. -/
@[expose] def SvcEndT (sX tE : State) : Prop :=
  ExcTakenDone svcFp sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t ∧
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧ { projRegs t with pc := (projRegs t).pc - k } = projRegs sX ∧
      SvcTag sX t k

theorem svc_entry_projEq {sX u tE t : State} (hI : ExecInvW svcFp sX u)
    {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) {rec : ExceptionRecord} {cls : ExceptionClass} (k : BitVec 64)
    (hEp : CycleEpilogueReady tE)
    (hRec : Iesb.Receipt Iesb.entrySub el rec (u.regs._PC + k) 0 u tE) (hOut : ExceptionOutcome cls u tE)
    (hv : ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (u.regs._Z[i]).extractLsb' 0 128)
    (hSE : SyncEnd tE t) : { projRegs t with pc := (projRegs t).pc - k } = projRegs sX := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  obtain ⟨q, d, _, helr, _, hps, _⟩ := hRec
  have hEL : tE.regs.PSTATE.EL = el := by
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hel0 : tE.regs.PSTATE.EL ≠ 0#2 := by rw [hEL]; rcases hel with rfl | rfl <;> decide
  have hELR : tE.regs.bank_BitVec_64 (elrOf tE.regs.PSTATE.EL) = u.regs._PC + k := by rw [hEL]; exact helr
  rw [projRegs_of_syncEnd hSE hEp hel0,
    projRegs_of_outcomeK k hEW.1.1.user.el0 hEW.1.1.user.aarch64 hOut hv hELR, projRegs_svc_call hI]

theorem svcTag_syncEnd {sX tE t : State} {k : BitVec 64} (hSE : SyncEnd tE t) (hEp : CycleEpilogueReady tE)
    (hTag : SvcTag sX tE k) : SvcTag sX t k := by
  have he := syncEnd_keeps_entryEsr hSE hEp
  unfold SvcTag at hTag ⊢
  rw [he]
  exact hTag

theorem svcEndT_of_entry {sX u tE : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW svcFp sX u)
    {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) {rec : ExceptionRecord} {cls : ExceptionClass} (k : BitVec 64)
    (hk : k = 0#64 ∨ k = 4#64) (hEp : CycleEpilogueReady tE) (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec (u.regs._PC + k) 0 u tE) (hOut : ExceptionOutcome cls u tE)
    (hEdscr : Register._EDSCR.get tE.regs = Register._EDSCR.get u.regs)
    (hv : ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (u.regs._Z[i]).extractLsb' 0 128)
    (hTag : SvcTag sX tE k) : SvcEndT sX tE := by
  have hD := excTakenDone_of_receipt svcFp_writeFpOK ha64 hI hel hEp hNoFar hRec hEdscr
  obtain ⟨_, _, t, hSE, hEd⟩ := id hD
  exact ⟨hD, t, hSE, hEd, k, hk, svc_entry_projEq hI hel k hEp hRec hOut hv hSE, svcTag_syncEnd hSE hEp hTag⟩

private theorem runOK2_takenT {Is Iw : State → Prop} {sX tE : State} (h : SvcEndT sX tE) :
    RunOK2 Is Iw (SvcEndT sX)
      (.error (.User (.Error_ExceptionTaken ())) tE : EStateM.Result (Sail.Error exception) State Unit) :=
  (runOK2_user (.Error_ExceptionTaken ()) tE).2
    ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using h⟩

theorem svc_calls_tagged {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    ∀ {α : Type} (c : Call α) (u : State),
      c.kind ∈ [CallKind.checkSupervisorTrap, .callSupervisor, .branchTargetException] →
      ExecInvP svcFp sX u → True → RunOK2 (ExecInvP svcFp sX) (SvcWeak sX) (SvcEndT sX) ((c.run : SailM α) u) := by
  intro α c u hk hP _
  have hI := hP.1
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have user : Debug.UserCtx u := hEW.1.1.user
  have hT := encNeT16_of_execInvW hI
  cases c with
  | exc e =>
    cases e with
    | callSupervisor imm =>
      obtain ⟨tE, el, rec, hrun, hEp, hel, hKind, hNoFar, hRec, hOut, hEdscr⟩ :=
        callSupervisor_call_from_s imm u hEW.1 hEW.2.1.1 hEW.2.1.2
      obtain ⟨tE', _, hrun', _, _, _, _, hv⟩ := callSupervisor_call_takenElrV imm u hEW.1 hEW.2.1.1 hEW.2.1.2
      obtain ⟨-, rfl⟩ := EStateM.Result.error.inj (hrun.symm.trans hrun')
      have hec := (entryEsr_class_of_receipt hRec hel user hT (ec := 0x15) (by rw [hKind]; rfl)
        (by rw [hKind]; rfl) (by simp [reports, hKind] <;> decide)).2
      show RunOK2 _ _ _ (AArch64_CallSupervisor imm u)
      rw [hrun]
      exact runOK2_takenT (svcEndT_of_entry ha64 hI hel 4#64 (Or.inr rfl) hEp hNoFar hRec hOut hEdscr hv
        ⟨fun _ => by rw [hec]; decide, fun _ _ => rfl⟩)
    | branchTargetException va =>
      obtain ⟨tE, el, rec, hrun, hEp, hel, hKind, hNoFar, hRec, hOut, hEdscr, hv⟩ :=
        branchTargetException_call_from_sV va u hEW.1 hEW.2.1.1 hT
      have hec := (entryEsr_class_of_receipt hRec hel user hT (ec := 0x0D) (by rw [hKind]; rfl)
        (by rw [hKind]; rfl) (by simp [reports, hKind] <;> decide)).2
      show RunOK2 _ _ _ (AArch64_BranchTargetException va u)
      rw [hrun]
      refine runOK2_takenT (svcEndT_of_entry ha64 hI hel 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv
        ⟨fun h => absurd h (by decide), fun _ h21 => by rw [hec] at h21; exact absurd h21 (by decide)⟩)
      rw [BitVec.add_zero]; exact hRec
    | checkSupervisorTrap imm =>
      show RunOK2 _ _ _ (AArch64_CheckForSVCTrap imm u)
      rcases checkSupervisorTrap_call_from_sV imm u hEW.1 hEW.2.1.1 hT with
        ⟨t, hrun, hSame, _⟩ | ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, hOut, hEdscr, hv⟩
      · rw [hrun]
        exact (runOK2_ok () t).2 ⟨execInvW_same hSame.1 hSame.2.1 hSame.2.2.1 hI, by rw [hSame.1]; exact hP.2⟩
      · have hTag : SvcTag sX tE 0#64 := ⟨fun h => absurd h (by decide), fun host _ =>
          (checkSupervisorTrap_host_not_taken imm u hEW.1
            (SvcHost.execInvW host (fun l hl => (by decide +kernel : ∀ l ∈ svcFp, l ∈ s3DataLocs) l hl) hI)
            tE hrun).elim⟩
        rw [hrun]
        refine runOK2_takenT (svcEndT_of_entry ha64 hI (Or.inr rfl) 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv
          hTag)
        rw [BitVec.add_zero]; exact hRec
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

/-- **The SVC run, tagged.** -/
theorem svc_run_tagged (real : Type) [SailReal real] {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (c : Case Forms.System.Svc.spec.Fields) (hc : c ∈ Forms.System.Svc.spec.cases) (x : Forms.System.Svc.spec.Fields)
    (hCh : (c.prog real x).DrawsSafe) {sExec : State} (hStart : ExecInvP svcFp sX sExec) :
    RunOK (SvcWeak sX) (SvcEndT sX) ((c.prog real x).run sExec) :=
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
    (svc_calls_tagged ha64) (fun _ _ h _ => by cases h) (c.prog real x)
    (svc_viewQuietP c hc real x) (svc_writes_see c hc real x)
    (Forms.System.Svc.witness.effects.calls_ok c hc real x) (svc_raises_nil c hc real x) hCh
    (fun _ => True) (callArgs_true _ _) sExec hStart trivial

end

end IsaWitness.Std.Release
