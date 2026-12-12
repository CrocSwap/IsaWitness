/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.EntryReturnSvcUndef
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Cycle.Proof.S3SvcCallsV
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3View0_7
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs
import all IsaWitness.Std.Cycle.Proof.S3CensusFpCore
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Arch.Exception.Defs.Drive
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.OutcomeFootprint
import all IsaWitness.Std.Cycle.Proof.S3SvcProjFrame

/-!
# SVC run at its exact footprint, closed through `SyncEnd` (pipeline D367 / A40, burn-5)

`svc_run_exact`: the SVC program, run from a start state with `ExecInvW svcFp sX`, ends (every taken exit: BTI,
the EL2 SVC trap, the supervisor call) in `SvcEnd sX`: the census-shaped `ExcTakenDone svcFp sX tE`, and after the
synchronous end `t`, the projected registers of `sX` with the reported PC rewound by `k` (`k = 0` for BTI and the
trap, which report the SVC itself; `k = 4` for the supervisor call). `svc_run_exact_start`: from the cycle start
(`S3HypBase`, `ReachExec`), with `projRegs s` on the right.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- `projRegs_of_svc` (pipeline) for any class and return offset `k`, with no intermediate `before` state. -/
theorem projRegs_of_outcomeK {cls : ExceptionClass} {s t : State} (k : BitVec 64)
    (hs : s.regs.PSTATE.EL = 0#2) (ha : s.regs.PSTATE.nRW = 0#1) (h : ExceptionOutcome cls s t)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (helr : t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC + k) :
    { projRegs t with pc := (projRegs t).pc - k } = projRegs s := by
  obtain ⟨el, rec, ret, off, hel, -, ht, hr, -⟩ := h
  have he : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := hel.imp_right Or.inl
  have hr' := hr
  obtain ⟨q, d, -, hret, -, -, -, -, hfp, -⟩ := hr'
  have hk := entryKept_of_receipt (extra := []) (s := s.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using hfp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := ret) (off := off)
    (s := s) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags) hs ha he ht hr hk hv
  rw [ht, hret] at helr
  rw [eq, helr]
  have cancel (pc : BitVec 64) : pc + k - k = pc := BitVec.add_sub_cancel _ _
  simp only [cancel, ← projRegs_pc_el0 hs]

theorem svcFp_writeFpOK : WriteFpOK svcFp := by
  unfold WriteFpOK S3CensusFpCore.WriteFpOKDedup
  refine ⟨fun el hel => ?_, S3CensusFpCore.pairwise_disj_of (by decide +kernel), by decide +kernel⟩
  rcases hel with rfl | rfl <;> exact ⟨S3CensusFpCore.pairwise_disj_of (by decide +kernel), by decide +kernel⟩

/-- The end of an SVC run at the exact footprint. -/
@[expose] def SvcEnd (sX tE : State) : Prop :=
  ExcTakenDone svcFp sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t ∧
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧ { projRegs t with pc := (projRegs t).pc - k } = projRegs sX

theorem svcEnd_of_entry {sX u tE : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW svcFp sX u)
    {el : BitVec 2} (hel : el = 1#2 ∨ el = 2#2) {rec : ExceptionRecord} {cls : ExceptionClass} (k : BitVec 64)
    (hk : k = 0#64 ∨ k = 4#64) (hEp : CycleEpilogueReady tE) (hNoFar : Exception.reportsFar rec.exceptype = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec (u.regs._PC + k) 0 u tE) (hOut : ExceptionOutcome cls u tE)
    (hEdscr : Register._EDSCR.get tE.regs = Register._EDSCR.get u.regs)
    (hv : ∀ i : Fin 32, (tE.regs._Z[i]).extractLsb' 0 128 = (u.regs._Z[i]).extractLsb' 0 128) :
    SvcEnd sX tE := by
  have hD := excTakenDone_of_receipt svcFp_writeFpOK ha64 hI hel hEp hNoFar hRec hEdscr
  obtain ⟨_, _, t, hSE, hEd⟩ := id hD
  refine ⟨hD, t, hSE, hEd, k, hk, ?_⟩
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  obtain ⟨q, d, _, helr, _, hps, _⟩ := hRec
  have hEL : tE.regs.PSTATE.EL = el := by
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hel0 : tE.regs.PSTATE.EL ≠ 0#2 := by rw [hEL]; rcases hel with rfl | rfl <;> decide
  have hELR : tE.regs.bank_BitVec_64 (elrOf tE.regs.PSTATE.EL) = u.regs._PC + k := by rw [hEL]; exact helr
  rw [projRegs_of_syncEnd hSE hEp hel0,
    projRegs_of_outcomeK k hEW.1.1.user.el0 hEW.1.1.user.aarch64 hOut hv hELR, projRegs_svc_call hI]

theorem runOK2_svcEnd {sX tE : State} (h : SvcEnd sX tE) :
    RunOK2 (ExecInvW svcFp sX) (ExecW sX) (SvcEnd sX)
      (.error (.User (.Error_ExceptionTaken ())) tE : EStateM.Result (Sail.Error exception) State Unit) :=
  (runOK2_user (.Error_ExceptionTaken ()) tE).2
    ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using h⟩

/-- The three SVC call obligations at the exact footprint. -/
theorem svc_calls_exact {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    ∀ {α : Type} (c : Call α) (u : State),
      c.kind ∈ [CallKind.checkSupervisorTrap, .callSupervisor, .branchTargetException] →
      ExecInvW svcFp sX u → True → RunOK2 (ExecInvW svcFp sX) (ExecW sX) (SvcEnd sX) ((c.run : SailM α) u) := by
  intro α c u hk hI _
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
      exact runOK2_svcEnd (svcEnd_of_entry ha64 hI hel 4#64 (Or.inr rfl) hEp hNoFar hRec hOut hEdscr hv)
    | branchTargetException va =>
      obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, hOut, hEdscr, hv⟩ :=
        branchTargetException_call_from_sV va u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hI)
      show RunOK2 _ _ _ (AArch64_BranchTargetException va u)
      rw [hrun]
      refine runOK2_svcEnd (svcEnd_of_entry ha64 hI hel 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv)
      rw [BitVec.add_zero]; exact hRec
    | checkSupervisorTrap imm =>
      show RunOK2 _ _ _ (AArch64_CheckForSVCTrap imm u)
      rcases checkSupervisorTrap_call_from_sV imm u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hI) with
        ⟨t, hrun, hSame, _⟩ | ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, hOut, hEdscr, hv⟩
      · rw [hrun]
        exact (runOK2_ok () t).2 (execInvW_same hSame.1 hSame.2.1 hSame.2.2.1 hI)
      · rw [hrun]
        refine runOK2_svcEnd (svcEnd_of_entry ha64 hI (Or.inr rfl) 0#64 (Or.inl rfl) hEp hNoFar ?_ hOut hEdscr hv)
        rw [BitVec.add_zero]; exact hRec
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

theorem callArgs_true (p : Prog) : ∀ G, p.CallArgs (fun _ _ => True) G := by
  induction p with
  | done => intro _; trivial
  | setRegs _ _ _ _ ih => intro _; exact ih _
  | bump _ _ ih => intro G; exact ih G
  | skip _ _ ih => intro G; exact ih G
  | peek _ _ ih => intro _ v; exact ih v _
  | choose _ _ _ ih => intro G v; exact ih v G
  | test _ _ _ iht ihe => intro _; exact ⟨iht _, ihe _⟩
  | call _ _ ih => intro _; exact ⟨fun _ _ => trivial, fun v => ih v _⟩
  | raise _ => intro _; trivial

theorem svc_raises_nil : ∀ c ∈ Forms.System.Svc.spec.cases, ∀ (real : Type) [SailReal real]
    (x : Forms.System.Svc.spec.Fields), (c.prog real x).Raises [] := fun c hc real _ x =>
  Prog.raises_nil_of_noRaise (Forms.System.Svc.witness.effects.raises_ok rfl c hc real x)

/-- **The SVC program at its exact footprint ends in `SvcEnd`.** -/
theorem svc_run_exact (real : Type) [SailReal real] {sX : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (c : Case Forms.System.Svc.spec.Fields) (hc : c ∈ Forms.System.Svc.spec.cases) (x : Forms.System.Svc.spec.Fields)
    (hCh : (c.prog real x).DrawsSafe) {sExec : State} (hStart : ExecInvW svcFp sX sExec) :
    RunOK (ExecW sX) (SvcEnd sX) ((c.prog real x).run sExec) :=
  prog_runOK_execInv (Q := fun _ _ => True) sX svcFp (S3CensusFpCore.pairwise_disj_of (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (svc_calls_exact ha64) (fun _ _ h _ => by cases h) (c.prog real x)
    (S3View.v_System_Svc c hc real x) (svc_writes_see c hc real x)
    (Forms.System.Svc.witness.effects.calls_ok c hc real x) (svc_raises_nil c hc real x) hCh
    (callArgs_true _ _) sExec hStart

/-- **From the cycle start:** the SVC program run from the pre-decode state ends with the cycle-start projection. -/
theorem svc_run_exact_start (real : Type) [SailReal real] {inv : InventoryWitnesses} {s : State}
    {c0 : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypBase inv s c0 acc) {sF sX : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (hReach : ReachExec s sF sX drawn w)
    (c : Case Forms.System.Svc.spec.Fields) (hc : c ∈ Forms.System.Svc.spec.cases) (x : Forms.System.Svc.spec.Fields)
    (hCh : (c.prog real x).DrawsSafe) :
    RunOK (ExecW sX) (fun tE => SvcEnd sX tE ∧ ∃ t, SyncEnd tE t ∧ ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s) ((c.prog real x).run sX) := by
  obtain ⟨hX, ha64, -⟩ := reachExec_execInv_base H hReach
  have h := svc_run_exact real ha64 c hc x hCh (sExec := sX) ⟨hX, Exception.restore_self svcFp sX.regs⟩
  have hp := projRegs_of_reachExec H hReach
  have hE : ∀ tE, SvcEnd sX tE → SvcEnd sX tE ∧ ∃ t, SyncEnd tE t ∧ ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧
      { projRegs t with pc := (projRegs t).pc - k } = projRegs s := fun tE hS => by
    obtain ⟨_, t', hSE, _, k, hk, hpr⟩ := id hS
    exact ⟨hS, t', hSE, k, hk, hpr.trans hp⟩
  revert h
  generalize (c.prog real x).run sX = r
  intro h
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact h
  · cases e with
    | User e =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      by_cases hT : IsExceptionTaken e
      · rw [if_pos hT] at h2 ⊢; exact hE t h2
      · rw [if_neg hT] at h2 ⊢; exact h2
    | _ => exact h

end

end IsaWitness.Std.Release
