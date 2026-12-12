/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.SvcTagged
public import IsaWitness.Std.Release.Premises.SvcFormEntry
public import IsaWitness.Std.Model.ProgTakenOnly
import all IsaWitness.Std.Release.Premises.SvcExactRun
import all IsaWitness.Std.Cycle.Proof.EntryExecCases
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Release.Premises.FetchProjection

/-!
# Tagged SVC form entry (burn-5, pipeline A40 tagged SvcCycleLift)

`svc_run_takenOnly`: the SVC program fails only by taking an exception (it raises nothing itself, and its three
calls end normally or take an exception). So the UNDEFINED / UNPREDICTABLE arm of `FormEntry` is impossible at an
SVC word.

`svc_formEntry_tagged`: a form entry at an SVC word ends with the start projection up to `k ∈ {0, 4}`, with
`k = 4 → class 21`, and at the host configuration class 21 gives `pc t - 4 = pc s` (pipeline's `EntryHostPC`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

private theorem svc_call_takenOnly {sX : State} :
    ∀ {α : Type} (c : Call α) (u : State),
      c.kind ∈ [CallKind.checkSupervisorTrap, .callSupervisor, .branchTargetException] → ExecInvW svcFp sX u →
      (∀ v t, (c.run : SailM α) u = .ok v t → ExecInvW svcFp sX t) ∧
      ∀ e t, (c.run : SailM α) u = .error e t → e = .User (.Error_ExceptionTaken ()) := by
  intro α c u hk hI
  have hEW := (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have hT := encNeT16_of_execInvW hI
  cases c with
  | exc e =>
    cases e with
    | callSupervisor imm =>
      obtain ⟨tE, _, _, hrun, -⟩ := callSupervisor_call_from_s imm u hEW.1 hEW.2.1.1 hEW.2.1.2
      show (∀ v t, AArch64_CallSupervisor imm u = .ok v t → _) ∧ ∀ e t, AArch64_CallSupervisor imm u = .error e t → _
      rw [hrun]
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
    | branchTargetException va =>
      obtain ⟨tE, _, _, hrun, -⟩ := branchTargetException_call_from_sV va u hEW.1 hEW.2.1.1 hT
      show (∀ v t, AArch64_BranchTargetException va u = .ok v t → _) ∧
        ∀ e t, AArch64_BranchTargetException va u = .error e t → _
      rw [hrun]
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
    | checkSupervisorTrap imm =>
      show (∀ v t, AArch64_CheckForSVCTrap imm u = .ok v t → _) ∧ ∀ e t, AArch64_CheckForSVCTrap imm u = .error e t → _
      rcases checkSupervisorTrap_call_from_sV imm u hEW.1 hEW.2.1.1 hT with
        ⟨t, hrun, hSame, _⟩ | ⟨tE, _, hrun, -⟩
      · rw [hrun]
        exact ⟨(fun _ _ h => by cases h; exact execInvW_same hSame.1 hSame.2.1 hSame.2.2.1 hI),
          (fun _ _ h => by cases h)⟩
      · rw [hrun]
        exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl)⟩
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

/-- **The SVC program fails only by taking an exception.** -/
theorem svc_run_takenOnly (real : Type) [SailReal real] {sX : State}
    (c : Case Forms.System.Svc.spec.Fields) (hc : c ∈ Forms.System.Svc.spec.cases) (x : Forms.System.Svc.spec.Fields)
    (hCh : (c.prog real x).DrawsSafe) {sExec : State} (hStart : ExecInvW svcFp sX sExec) {e : Sail.Error exception}
    {u : State} (h : (c.prog real x).run sExec = .error e u) : e = .User (.Error_ExceptionTaken ()) :=
  prog_takenOnly (Is := ExecInvW svcFp sX) (ws := [Loc.bInt ArmFull.Bank_Int.SEE])
    (cs := [CallKind.checkSupervisorTrap, .callSupervisor, .branchTargetException])
    (fun g fp hfp fr s hs =>
      execInvW_set svcFp (S3CensusFpCore.pairwise_disj_of (by decide +kernel)) g fp
        (fun l hl => (by decide +kernel : ∀ l ∈ [Loc.bInt ArmFull.Bank_Int.SEE], l ∈ svcFp) l (hfp l hl))
        (fun l hl => (by decide +kernel : ∀ l ∈ [Loc.bInt ArmFull.Bank_Int.SEE], l ∈ s3DataLocs) l (hfp l hl))
        (fun r hr l hl => (by unfold Iesb.entryReadLocs; decide +kernel :
          ∀ r ∈ Iesb.entryReadLocs, ∀ l ∈ [Loc.bInt ArmFull.Bank_Int.SEE], UserView.LocAlg.overlap r l = false)
          r hr l (hfp l hl)) fr s hs)
    (fun _ _ hr hm ht h => execInvW_same hr hm ht h)
    (fun c u hk hI => svc_call_takenOnly c u hk hI)
    (c.prog real x) (svc_writes_see c hc real x) (Forms.System.Svc.witness.effects.calls_ok c hc real x)
    (svc_raises_nil c hc real x) hCh sExec hStart e u h

/-- **Tagged SVC form entry.** The rewind `k` is 4 only with class 21, and at the host configuration class 21
gives `pc t - 4 = pc s`. -/
theorem svc_formEntry_tagged (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} (start : L1CycleStartPremises357S inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) (h : FormEntry real inv s t) :
    ∃ k : BitVec 64, (k = 0#64 ∨ k = 4#64) ∧ { projRegs t with pc := (projRegs t).pc - k } = projRegs s ∧
      (k = 4#64 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21) ∧
      (SvcHost s → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 → (projRegs t).pc - 4#64 = (projRegs s).pc) := by
  obtain ⟨sF, sX, drawn, w, sExec, u, d, cs, hReach, hform, hcase⟩ := h
  have H := start.toS3Hyp
  have a64 : s.regs.PSTATE.nRW = 0#1 := (userReadyCycle_to_stepReady H.ready H.hnoReset).user.aarch64
  have hsvc := svcWord_of_reachExec a64 H.hnoReset hw hReach
  have canon := start.word.invCanon
  obtain ⟨hcs, -, hsel⟩ := hform
  have hX : sExec = sX ∧ classify inv w = some d := by
    rcases hsel with ⟨hcl, e⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, hsee, -, -⟩
    · exact ⟨e, hcl⟩
    · exfalso
      obtain ⟨hf0, hw0⟩ := decoded_svc canon hsvc hcl0
      obtain ⟨f0, W0, inInv0, x0⟩ := d0
      dsimp only at hf0 hw0 c0 hc0 hrun0
      subst hf0
      obtain rfl := eq_of_heq hw0
      have hns := (S3SeeRaiserCensus.noSee_fullInventory _ _ fullInventory_svc (by decide) real c0 hc0 x0).run
        (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
        (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ fullInventory_svc real c0 hc0 x0) hrun0
      rw [hns] at hsee
      cases hsee
  obtain ⟨rfl, hcl⟩ := hX
  obtain ⟨hf, hW⟩ := decoded_svc canon hsvc hcl
  clear hcl
  obtain ⟨f, W, inInv, x⟩ := d
  dsimp only at hf hW cs hcs hcase
  subst hf
  obtain rfl := eq_of_heq hW
  obtain ⟨hXinv, ha64X, -⟩ := reachExec_execInv_base H.toS3HypBase hReach
  have hP : ExecInvP svcFp sExec sExec := execInvP_start ⟨hXinv, Exception.restore_self svcFp sExec.regs⟩
  have hCh := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ fullInventory_svc real cs hcs x
  have hp := projRegs_of_reachExec H.toS3HypBase hReach
  rcases hcase with ⟨e, hrun, hundef, -, -, -⟩ | ⟨hrun, -, hend⟩
  · have he := svc_run_takenOnly real cs hcs x hCh hP.1 hrun
    cases he
    simp [IsUNDEFINED, IsUNPREDICTABLE] at hundef
  · have R := svc_run_tagged real ha64X cs hcs x hCh hP
    rw [hrun] at R
    obtain ⟨-, hR⟩ := R
    simp only [IsExceptionTaken, ite_true] at hR
    obtain ⟨-, t', hSE, -, k, hk, hpr, htag⟩ := hR
    have ht : t' = t := by
      have e := hSE.1.symm.trans hend.1
      simp only [EStateM.Result.ok.injEq, true_and] at e
      exact e
    subst ht
    have heq := hpr.trans hp
    refine ⟨k, hk, heq, htag.1, fun host h21 => ?_⟩
    have hk4 := htag.2 (SvcHost.reachExec host H.toS3HypBase hReach) h21
    subst hk4
    exact congrArg (fun r => r.pc) heq

end

end IsaWitness.Std.Release
