/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxInterrupt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Defs
public import IsaWitness.Std.Cycle.Proof.S3UserSysFp
import all IsaWitness.Std.Cycle.Proof.S3UserSysFp
import all IsaWitness.Std.Cycle.Proof.S3El3Traps
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

/-!
# S3: timed `WFET` / `WFIT` with the EL3 trap as an allowed outcome (decision 111, option B)

Generated from `S3WaitHint` (plain WFE/WFI, which already carries the EL3 branch through `WfxEl3Trap`) by
substituting the timed wait types and reusing the timed helpers of `S3TimedWaitCall`. Replaces the
`SCR_EL3.TWE/TWI = 0` premise of `hintWfeTimed_runOK2` / `hintWfiTimed_runOK2` with `WfxEl3TrapT W sX`,
discharged from `EL3TrapsAt` in `S3El3RouteDischarge` (`wfxEl3TrapT_of_el3TrapsAt`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false


public section

/-- `RunOK2` is monotone in the taken-exception end (local copy of `S3PartTaken.runOK2_weaken_taken`,
which this module cannot import). -/
private theorem runOK2_weaken_taken {α : Type} {Is Iw : IsaWitness.Std.State → Prop}
    {E1 E2 : IsaWitness.Std.State → Prop} {r : EStateM.Result (Sail.Error exception) IsaWitness.Std.State α}
    (hE : ∀ t, E1 t → E2 t) (h : RunOK2 Is Iw E1 r) : RunOK2 Is Iw E2 r := by
  cases r with
  | ok a s => exact h
  | error e s =>
    cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact hE s h.2
      · simp only [ht] at h ⊢; exact h.2
    | _ => exact h


def WfxEl3TrapT (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  ∀ (event : Bool) (t : IsaWitness.Std.State), ExecInvW W sX t → hasEL3 t.regs = true →
    (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get t.regs)
      else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get t.regs)) = 1#1 →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 t)

private theorem bit1_casesT (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by revert b; decide

private theorem hasEL3_of_execInvWT {W : Footprint} {sX t : IsaWitness.Std.State} (h : ExecInvW W sX t) :
    hasEL3 t.regs = true := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 h).1).1
  exact (haveEL3_eq t.regs (execConfig_of_ready hExec hSync).noAArch32Above).symm.trans hExec.2.2.1

private theorem wfeTrapDelay_same3T (s : IsaWitness.Std.State) :
    ∃ de d t, WFETrapDelay EL3 s = .ok (de, d) t ∧ Drive.Same s t := by
  let a := bumpState 728 s
  let b := bumpState 729 a
  obtain ⟨v1, hv1⟩ := undef_pure .bool trivial (nextLabel 728 s) a
  obtain ⟨v2, hv2⟩ := undef_pure .int trivial (nextLabel 729 a) b
  have h1 : undefined_bool_at (nextLabel 728 s) () a = .ok v1 a := hv1
  have h2 : undefined_int_at (nextLabel 729 a) () b = .ok v2 b := hv2
  have aDef : bumpState 728 s = a := rfl
  have bDef : bumpState 729 a = b := rfl
  simp only [WFETrapDelay, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, h1, h2,
    show (EL3 == EL1) = false from rfl, show (EL3 == EL2) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, PreSail.readReg_apply, pure, EStateM.pure]
  exact ⟨_, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem wfxTrapT_noOk (event : Bool) (target : BitVec 2) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (higher : target ≠ EL0) (v : Unit) (f : IsaWitness.Std.State) :
    AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) target s ≠ .ok v f := by
  obtain ⟨_, before, ⟨rec, el, _, _, _, _, rfl⟩, _, hEq⟩ := wfxTrapTimed_handoff event target s cfg higher
  intro h
  exact UserView.Decode.takeException_noOk el rec _ 0 before v f (hEq.symm.trans h)

private theorem wfxEl3T_err {W : Footprint} {sX : IsaWitness.Std.State} (hEl3 : WfxEl3TrapT W sX) (event : Bool)
    {t : IsaWitness.Std.State} (ht : ExecInvW W sX t) (h3 : hasEL3 t.regs = true)
    (htw : (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get t.regs)
      else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get t.regs)) = 1#1) :
    ∃ e final, AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 t = .error e final ∧
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
        (.error e final : EStateM.Result (Sail.Error exception) IsaWitness.Std.State Unit) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have hNo := wfxTrapT_noOk event EL3 t (execConfig_of_ready hExec hSync) (by decide)
  have hR := hEl3 event t ht h3 htw
  generalize AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 t = r at hR hNo
  cases r with
  | ok v f => exact absurd rfl (hNo v f)
  | error e f => exact ⟨e, f, rfl, hR⟩

private theorem runOK2_bind_errT {α β : Type} {Is Iw E : IsaWitness.Std.State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : IsaWitness.Std.State} {e : Sail.Error exception}
    (hm : m s = .error e t) (he : RunOK2 Is Iw E (.error e t : EStateM.Result _ _ β)) :
    RunOK2 Is Iw E ((m >>= k) s) := by
  change RunOK2 Is Iw E (EStateM.bind m k s)
  rw [EStateM.bind, hm]; exact he

private theorem wfeFinish_runOK2E3 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hEl3 : WfxEl3TrapT W sX) (timeout : Int)
    (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true) ∨
      (tel = EL3 ∧ _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeFinish timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeFinish
  cases tr
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht, hIt⟩ := waitForEvent_execInvW hWd hWait hI timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · have hw23 : (if true = true then (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw23 ?_
    simp only [↓reduceIte]
    obtain ⟨de, d, q1, hDel, hSame1⟩ : ∃ de d q1, WFETrapDelay tel u = .ok (de, d) q1 ∧ Drive.Same u q1 := by
      rcases hTel rfl with h1 | h2 | ⟨rfl, _⟩
      · exact wfeTrapDelay_same u cfg (Or.inl h1)
      · exact wfeTrapDelay_same u cfg (Or.inr h2)
      · exact wfeTrapDelay_same3T u
    refine runOK2_bind_ok hDel ?_
    obtain ⟨w25, hWait25⟩ : ∃ b, WaitForEventUntilDelay de d q1 = .ok b (bumpState 8 q1) := ⟨_, rfl⟩
    refine runOK2_bind_ok hWait25 ?_
    have hIq2 : ExecInvW W sX (bumpState 8 q1) :=
      execInvW_of_same hI hSame1.1 hSame1.2.1 hSame1.2.2.1
    cases w25
    · simp only [Bool.not_false, ↓reduceIte]
      have hQ : (bumpState 8 q1).regs = u.regs := hSame1.1
      obtain ⟨e, final, hTrap, hR⟩ : ∃ e final, AArch64_WFxTrap (if true then .WFxType_WFET else .WFxType_WFIT) tel
          (bumpState 8 q1) = .error e final ∧ RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
            (.error e final : EStateM.Result (Sail.Error exception) IsaWitness.Std.State Unit) := by
        rcases hTel rfl with h1 | h2 | ⟨rfl, hTwe⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTaken hW ha64 hIq2 true (Or.inl h1)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTaken hW ha64 hIq2 true (Or.inr ⟨h2.1, by rw [hQ]; exact h2.2⟩)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · exact wfxEl3T_err hEl3 true hIq2 (hasEL3_of_execInvWT hIq2) (by simp only [ite_true]; rw [hQ]; exact hTwe)
      simp only [ite_true] at hTrap; rw [hTrap]
      exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
      exact (runOK2_ok () _).2 hIq2

private theorem wfeStepEl3_runOK2E3 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl3 timeout tel tr u) := by
  rcases bit1_casesT (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwe1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    unfold wfeStepEl3
    cases tr
    · have hQEL3 : HaveEL EL3 u = .ok true u := by
        rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
      have hw19 : (do
          if ((← do if (!false : Bool) then HaveEL EL3 else pure false) : Bool) then
            (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
          else pure false) u = .ok true u := by
        change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
        simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
          show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
      refine runOK2_bind_ok hw19 ?_
      cases hTw : featureAt u.regs .FEAT_TWED
      · have hC3 := checkWfxTrapTimed_run true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = false := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
        have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFET u = .ok () (wfxTrapCheckState EL3 u) := by
          simpa [wfxTypeTimed, hT3] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
            else pure (tel, false)) u = .ok (tel, false) (wfxTrapCheckState EL3 u) := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3ok, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        have hS3 := wfxTrapCheckState_same EL3 u
        exact wfeFinish_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) hEl3
          timeout tel false (fun h => by cases h)
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, false) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hNoEl3B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinish_runOK2E3 hW hWd hWait ha64 hI hEl3 timeout EL3 false (fun h => by cases h)
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinish_runOK2E3 hW hWd hWait ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwe1B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwe1]; rfl
    unfold wfeStepEl3
    cases tr
    · have hQEL3 : HaveEL EL3 u = .ok true u := by
        rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
      have hw19 : (do
          if ((← do if (!false : Bool) then HaveEL EL3 else pure false) : Bool) then
            (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
          else pure false) u = .ok true u := by
        change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
        simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
          show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
      refine runOK2_bind_ok hw19 ?_
      cases hTw : featureAt u.regs .FEAT_TWED
      · have hC3 := checkWfxTrapTimed_run true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = true := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwe1B]
        have hS3 := wfxTrapCheckState_same EL3 u
        have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
        obtain ⟨e, final, hTrap, hR⟩ := wfxEl3T_err hEl3 true hIc (hasEL3_of_execInvWT hIc)
          (by simp only [ite_true]; rw [hS3.1]; exact hTwe1)
        simp only [ite_true] at hTrap
        have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFET u = .error e final := by
          simpa [wfxTypeTimed, hT3, hTrap] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
            else pure (tel, false)) u = .error e final := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3err]
        refine runOK2_bind_errT hStep ?_
        exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFET; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, true) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hTwe1B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinish_runOK2E3 hW hWd hWait ha64 hI hEl3 timeout EL3 true (fun _ => Or.inr (Or.inr ⟨rfl, hTwe1⟩))
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinish_runOK2E3 hW hWd hWait ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))

private theorem wfeStepEl2_runOK2E3 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl2 timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeStepEl2
  cases tr
  · have hEl2Run := el2Query_run u cfg.noAArch32Above cfg.aa64el0
    let q2 := BtiStep.bumpsState (el2Sites u.regs) u
    have hS2 : Drive.Same u q2 := bumpsState_same (el2Sites u.regs) u
    cases hEn : el2At u.regs
    · have hw13 : (do
          if ((← do
               if ((← do
                    if (!false : Bool) then
                      (do if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                          then pure true
                          else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool)))
                    else pure false) : Bool) then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) u = .ok false q2 := by
        simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pstate_get, hEL0, beq_self_eq_true, pure, EStateM.pure, hEl2Run, hEn, Bool.false_eq_true, q2]
      refine runOK2_bind_ok hw13 ?_
      refine runOK2_bind_ok (v := (tel, false)) (t := q2) rfl ?_
      exact wfeStepEl3_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        hEl3 timeout tel false (fun h => by cases h)
    · have cfg2 : ReadyBtiStep.ExecutionConfig q2.regs := hS2.1.symm ▸ cfg
      have hHostRun := isInHost_run q2 cfg2.el0 cfg2.noAArch32Above cfg2.aa64el0
      let q3 := BtiStep.bumpsState (hostSites q2.regs) q2
      have hS3 : Drive.Same u q3 := by
        have hb := bumpsState_same (hostSites q2.regs) q2
        exact ⟨hb.1.trans hS2.1, hb.2.1.trans hS2.2.1, hb.2.2.1.trans hS2.2.2.1, hb.2.2.2.trans hS2.2.2.2⟩
      have hw13 : (do
          if ((← do
               if ((← do
                    if (!false : Bool) then
                      (do if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                          then pure true
                          else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool)))
                    else pure false) : Bool) then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) u = .ok (!hostAt q2.regs) q3 := by
        simp only [Bool.not_false, ↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pstate_get, hEL0, beq_self_eq_true, pure, EStateM.pure, hEl2Run, hEn, hHostRun, q2, q3]
      refine runOK2_bind_ok hw13 ?_
      cases hH : hostAt q2.regs
      · simp only [Bool.not_false]
        cases hTw : featureAt u.regs .FEAT_TWED
        · have hC2 := checkWfxTrapTimed_run true EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
          cases hT2 : wfxTrapControl true EL2 q3.regs
          · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFET q3 = .ok () (wfxTrapCheckState EL2 q3) := by
              simpa [wfxTypeTimed, hT2] using hC2
            have hStep : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
                else pure (tel, false)) q3 = .ok (tel, false) (wfxTrapCheckState EL2 q3) := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2ok, pure, EStateM.pure]
            refine runOK2_bind_ok hStep ?_
            have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            exact wfeStepEl3_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
              hEl3 timeout tel false (fun h => by cases h)
          · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
            obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI4 true (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
            have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFET q3 =
                .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [ite_true] at hTrap; simpa [wfxTypeTimed, hT2, hTrap] using hC2
            have hErr : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
                else pure (tel, false)) q3 = .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2e]
            exact runOK2_bind_err hErr ((runOK2_user (.Error_ExceptionTaken ()) final).2
              ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
        · have hStep : (do
              if true then
                (do let w14 ← HaveTWEDExt ()
                    if w14 then
                      (do let w15 ← readReg Register.HCR_EL2
                          pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                    else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFET; pure (tel, false)))
              else pure (tel, false)) q3 =
              .ok (EL2, (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1 : Bool)) q3 := by
            simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
              PreSail.readReg_apply, pure, EStateM.pure]
          refine runOK2_bind_ok hStep ?_
          exact wfeStepEl3_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
            hEl3 timeout EL2 (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1)
            (fun _ => .inr ⟨rfl, hS3.1.symm ▸ hEn⟩)
      · simp only [Bool.not_true]
        refine runOK2_bind_ok (v := (tel, false)) (t := q3) rfl ?_
        exact wfeStepEl3_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout tel false (fun h => by cases h)
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
    exact wfeStepEl3_runOK2E3 hW hWd hWait ha64 hI hEl3 timeout tel true hTel

private theorem wfeTailTimed_runOK2E3 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX)
    (timeout : Int) (seed : BitVec 2) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfeTailTimed timeout seed u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeTailTimed
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  cases hTw : featureAt u.regs .FEAT_TWED
  · have hC1 := checkWfxTrapTimed_run true EL1 u cfg (.inl rfl)
    have hS1 := wfxTrapCheckState_same EL1 u
    cases hT1 : wfxTrapControl true EL1 u.regs
    · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFET u = .ok () (wfxTrapCheckState EL1 u) := by
        simpa [wfxTypeTimed, hT1] using hC1
      have hStep : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
          else pure (seed, false)) u = .ok (seed, false) (wfxTrapCheckState EL1 u) := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1ok, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      exact wfeStepEl2_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
        hEl3 timeout seed false (fun h => by cases h)
    · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
      obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI1 true (.inl rfl)
      have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFET u =
          .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [ite_true] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
      have hErr : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
          else pure (seed, false)) u = .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1e]
      exact runOK2_bind_err hErr ((runOK2_user (.Error_ExceptionTaken ()) final).2
        ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
  · have hSctlr := LdstKit.sctlr1_run u cfg.el0 cfg.noAArch32Above cfg.aa64el0
    let u1 := bumpState 667 (skipState (LdstKit.regime0Sites u.regs) u)
    have hS1 : Drive.Same u u1 := skipState_same (LdstKit.regime0Sites u.regs) u
    have hStep : (do
        if ((u.regs.PSTATE.EL == EL0) : Bool) then
          (do let w5 ← HaveTWEDExt ()
              if w5 then
                (do let sctlr ← SCTLR_read__1 ()
                    pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
              else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFET; pure (seed, false)))
        else pure (seed, false)) u =
        .ok (EL1, (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1 : Bool)) u1 := by
      simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
        hTw, hSctlr, pure, EStateM.pure, u1]
    refine runOK2_bind_ok hStep ?_
    exact wfeStepEl2_runOK2E3 hW hWd hWait ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
      hEl3 timeout EL1 (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1) (fun _ => .inl rfl)

theorem hintWfeTimedE3_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFE timeout .WFxType_WFET u) := by
  let a := bumpState 730 u
  let b := bumpState 731 a
  let c := bumpState 732 b
  let d := bumpState 733 c
  have aDef : bumpState 730 u = a := rfl
  have bDef : bumpState 731 a = b := rfl
  have cDef : bumpState 732 b = c := rfl
  have dDef : bumpState 733 c = d := rfl
  obtain ⟨vA, drawA⟩ : ∃ v, undefined_int_at (nextLabel 730 u) () a = .ok v a := ⟨_, rfl⟩
  obtain ⟨vB, drawB⟩ : ∃ v, undefined_bool_at (nextLabel 731 a) () b = .ok v b := ⟨_, rfl⟩
  obtain ⟨vC, drawC⟩ : ∃ v, undefined_SCTLRType (nextLabel 732 b) () c = .ok v c := ⟨_, rfl⟩
  obtain ⟨vD, drawD⟩ : ∃ v, undefined_bool_at (nextLabel 733 c) () d = .ok v d := ⟨_, rfl⟩
  have hId : ExecInvW W sX d := execInvW_of_same hI rfl rfl rfl
  have hEvLoc : Loc.bBitVec_1 .EventRegister ∈ W := hWait _ (by decide)
  unfold Hint_WFE
  refine runOK2_bind_ok (show (do undefined_int_at (← occLabel 730) ()) u = .ok vA a by
    simp only [Bind.bind, EStateM.bind, occLabel_run, aDef, drawA]) ?_
  refine runOK2_bind_ok (show (do undefined_bool_at (← occLabel 731) ()) a = .ok vB b by
    simp only [Bind.bind, EStateM.bind, occLabel_run, bDef, drawB]) ?_
  refine runOK2_bind_ok (show (do undefined_SCTLRType (← occLabel 732) ()) b = .ok vC c by
    simp only [Bind.bind, EStateM.bind, occLabel_run, cDef, drawC]) ?_
  refine runOK2_bind_ok (show (do undefined_bool_at (← occLabel 733) ()) c = .ok vD d by
    simp only [Bind.bind, EStateM.bind, occLabel_run, dDef, drawD]) ?_
  refine runOK2_bind_ok (show IsEventRegisterSet () d = .ok (Register.EventRegister.get d.regs == 1#1) d from rfl) ?_
  cases hEv : (Register.EventRegister.get d.regs == 1#1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFt : featureAt d.regs .FEAT_WFxT
    · have hw3 : (do if (← HaveFeatWFxT ()) then LocalTimeoutEvent timeout else pure false) d = .ok false d := by
        simp only [Bind.bind, EStateM.bind, HaveFeatWFxT, feature_run, hFt, Bool.false_eq_true, ↓reduceIte,
          pure, EStateM.pure]
      refine runOK2_bind_ok hw3 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      let m := bumpState 734 d
      obtain ⟨seed, hSeed⟩ : ∃ v, undefined_bitvector_at (nextLabel 734 d) 2 m = .ok v m := ⟨_, rfl⟩
      refine runOK2_bind_ok (show (do undefined_bitvector_at (← occLabel 734) 2) d = .ok seed m by
        simp only [Bind.bind, EStateM.bind, occLabel_run, hSeed, m]) ?_
      exact wfeTailTimed_runOK2E3 hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
    · obtain ⟨elapsed, hTimeout⟩ : ∃ b', LocalTimeoutEvent timeout d = .ok b' (bumpState 8 d) := ⟨_, rfl⟩
      have hw3 : (do if (← HaveFeatWFxT ()) then LocalTimeoutEvent timeout else pure false) d =
          .ok elapsed (bumpState 8 d) := by
        simp only [Bind.bind, EStateM.bind, HaveFeatWFxT, feature_run, hFt, ↓reduceIte, hTimeout]
      refine runOK2_bind_ok hw3 ?_
      cases elapsed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let m := bumpState 734 (bumpState 8 d)
        obtain ⟨seed, hSeed⟩ : ∃ v, undefined_bitvector_at (nextLabel 734 (bumpState 8 d)) 2 m = .ok v m := ⟨_, rfl⟩
        refine runOK2_bind_ok (show (do undefined_bitvector_at (← occLabel 734) 2) (bumpState 8 d) = .ok seed m by
          simp only [Bind.bind, EStateM.bind, occLabel_run, hSeed, m]) ?_
        exact wfeTailTimed_runOK2E3 hW hWd hWait ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
      · simp only [↓reduceIte]
        exact endOfInstruction_runOK2 (execInvW_of_same hId rfl rfl rfl)
  · simp only [↓reduceIte, ClearEventRegister, PreSail.writeReg_apply]
    exact (runOK2_ok () _).2 (execInvW_set_waitLoc hWd (by decide) hEvLoc _ (frames_eventReg 0#1) hId)

private theorem wfiStepEl3_runOK2E3 {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiStepEl3 timeout u) := by
  rcases bit1_casesT (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwi1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_run false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = false := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
    have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL3 u) := by
      simpa [wfxTypeTimed, hT3] using hC3
    refine runOK2_bind_ok hC3ok ?_
    have hS3 := wfxTrapCheckState_same EL3 u
    obtain ⟨t, ht, hIt⟩ := waitForInterrupt_execInvW hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwi1B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwi1]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_run false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = true := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwi1B]
    have hS3 := wfxTrapCheckState_same EL3 u
    have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
    obtain ⟨e, final, hTrap, hR⟩ := wfxEl3T_err hEl3 false hIc (hasEL3_of_execInvWT hIc)
      (by simp only [Bool.false_eq_true, ite_false]; rw [hS3.1]; exact hTwi1)
    simp only [Bool.false_eq_true, ite_false] at hTrap
    have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .error e final := by
      simpa [wfxTypeTimed, hT3, hTrap] using hC3
    refine runOK2_bind_errT hC3err ?_
    exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) hR

private theorem wfiTailTimed_runOK2E3 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX) (wfiTailTimed timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfiTailTimed
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  simp only [hEL0, beq_self_eq_true, ↓reduceIte]
  have hC1 := checkWfxTrapTimed_run false EL1 u cfg (.inl rfl)
  have hS1 := wfxTrapCheckState_same EL1 u
  cases hT1 : wfxTrapControl false EL1 u.regs
  · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL1 u) := by
      simpa [wfxTypeTimed, hT1] using hC1
    refine runOK2_bind_ok hC1ok ?_
    let q1 := wfxTrapCheckState EL1 u
    have hq1r : q1.regs = u.regs := hS1.1
    have hQ1EL0 : (Register.PSTATE.get q1.regs).EL = EL0 := hq1r.symm ▸ hEL0
    have cfg1 : ReadyBtiStep.ExecutionConfig q1.regs := hS1.1.symm ▸ cfg
    have hEl2Run := el2Query_run q1 cfg1.noAArch32Above cfg1.aa64el0
    let q2 := BtiStep.bumpsState (el2Sites q1.regs) q1
    have hS2 : Drive.Same u q2 := by
      have hb := bumpsState_same (el2Sites q1.regs) q1
      exact ⟨hb.1.trans hS1.1, hb.2.1.trans hS1.2.1, hb.2.2.1.trans hS1.2.2.1, hb.2.2.2.trans hS1.2.2.2⟩
    cases hEn : el2At u.regs
    · have hw15 : (do
          if ((← do
               if ((← do
                    if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                    then pure true
                    else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool))) : Bool)
               then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) q1 = .ok false q2 := by
        simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hq1r, hEL0,
          beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
        rw [hEl2Run]; simp only [hq1r, hEn, Bool.false_eq_true, ↓reduceIte, EStateM.pure, q2]
      refine runOK2_bind_ok hw15 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiStepEl3_runOK2E3 hWd hWait (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        hEl3 timeout
    · have cfg2 : ReadyBtiStep.ExecutionConfig q2.regs := hS2.1.symm ▸ cfg
      have hHostRun := isInHost_run q2 cfg2.el0 cfg2.noAArch32Above cfg2.aa64el0
      let q3 := BtiStep.bumpsState (hostSites q2.regs) q2
      have hS3 : Drive.Same u q3 := by
        have hb := bumpsState_same (hostSites q2.regs) q2
        exact ⟨hb.1.trans hS2.1, hb.2.1.trans hS2.2.1, hb.2.2.1.trans hS2.2.2.1, hb.2.2.2.trans hS2.2.2.2⟩
      have hw15 : (do
          if ((← do
               if ((← do
                    if ((← do let w ← readReg Register.PSTATE; pure (w.EL == EL0 : Bool)) : Bool)
                    then pure true
                    else (do let w ← readReg Register.PSTATE; pure (w.EL == EL1 : Bool))) : Bool)
               then EL2Enabled () else pure false) : Bool) then
            (do let w ← IsInHost (); pure (!w : Bool))
          else pure false) q1 = .ok (!hostAt q2.regs) q3 := by
        simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hq1r, hEL0,
          beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
        rw [hEl2Run]; simp only [hq1r, hEn, ↓reduceIte]; rw [← hq1r, EStateM.bind, hHostRun]; rfl
      refine runOK2_bind_ok hw15 ?_
      cases hH : hostAt q2.regs
      · simp only [Bool.not_false, ↓reduceIte]
        have hC2 := checkWfxTrapTimed_run false EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
        cases hT2 : wfxTrapControl false EL2 q3.regs
        · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 = .ok () (wfxTrapCheckState EL2 q3) := by
            simpa [wfxTypeTimed, hT2] using hC2
          refine runOK2_bind_ok hC2ok ?_
          have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          exact wfiStepEl3_runOK2E3 hWd hWait (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
            hEl3 timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI4 false (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT2, hTrap] using hC2
          exact runOK2_bind_err hC2e ((runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3_runOK2E3 hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout
  · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTaken hW ha64 hI1 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
    exact runOK2_bind_err hC1e ((runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)

theorem hintWfiTimedE3_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocs, l ∈ W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3TrapT W sX) (timeout : Int) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFI timeout .WFxType_WFIT u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hNoTme : featureAt u.regs .FEAT_TME = false := hSync.2.1
  obtain ⟨pending, sample, hIrq, hSampleSame⟩ := interruptPending_same u cfg
  unfold Hint_WFI
  have hw2 : (HaveTME () >>= fun b => if b then (do let w ← readReg Register.TSTATE; pure (w.depth >b 0 : Bool))
      else pure false) u = .ok false u := by
    simp only [Bind.bind, EStateM.bind, HaveTME, feature_run, hNoTme, Bool.false_eq_true, ↓reduceIte,
      pure, EStateM.pure]
  refine runOK2_bind_ok hw2 ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pending
  · cases hFt : featureAt u.regs .FEAT_WFxT
    · have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
          .ok false sample := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, pure, EStateM.pure]
      refine runOK2_bind_ok hw7 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiTailTimed_runOK2E3 hW hWd hWait ha64
        (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
        hEl3 timeout
    · obtain ⟨elapsed, hTimeout⟩ : ∃ b, LocalTimeoutEvent timeout sample = .ok b (bumpState 8 sample) := ⟨_, rfl⟩
      have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
          .ok elapsed (bumpState 8 sample) := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, hTimeout]
      refine runOK2_bind_ok hw7 ?_
      cases elapsed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact wfiTailTimed_runOK2E3 hW hWd hWait ha64
          (execInvW_of_same (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
          hEl3 timeout
      · simp only [↓reduceIte]
        exact endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
  · have hw7 : (do
        if ((← do InterruptPending ()) : Bool) then pure true
        else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
        .ok true sample := by
      simp only [Bind.bind, EStateM.bind, hIrq, ↓reduceIte, pure, EStateM.pure]
    refine runOK2_bind_ok hw7 ?_
    simp only [↓reduceIte]
    exact endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)

/-- `WfxEl3TrapT` from the EL3 trap gap. -/
theorem wfxEl3TrapT_of_el3TrapsAt {W : Footprint} (hW : WriteFpOK W) {sX : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hT : EL3TrapsAt W sX) : WfxEl3TrapT W sX := by
  unfold EL3TrapsAt at hT
  intro event t ht h3 htw
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨action, before, ⟨rec, el, hAllowed, hKind, _, hNoPa, rfl⟩, same, hEq⟩ :=
    wfxTrapTimed_handoff event EL3 t cfg (by decide)
  change RunOK2 _ _ _ (AArch64_WFxTrap (wfxTypeTimed event) EL3 t)
  rw [hEq]
  have hKindLive : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact Or.inl (by simp [EntryReportKind])
  have hNoFarC : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rw [hKind]; rfl
  have hNoFar : Exception.reportsFar rec.exceptype = false := by
    rw [hKind]; rfl
  rcases hAllowed with ⟨rfl, hen⟩ | rfl
  · -- `HCR_EL2.TGE` redirect: an ordinary EL2 entry.
    have hEncNe : t.regs.__ThisInstrEnc ≠ .__T16 := by
      rw [thisInstrA64_iff.1 hA64Enc]; intro h; cases h
    obtain ⟨final, hTake, hEp, hRec, _, hEdscr⟩ :=
      taken_of_handoff_edscr t before EL2 rec t.regs._PC 0 hExec hSync hEncNe same (.inr rfl)
        (fun _ => el2Enabled_of_el2At hExec.1.user hen) hKindLive hNoPa hNoFarC
    rw [hTake]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken],
        by simpa [IsExceptionTaken] using
          excTakenDone_of_receipt hW ha64 ht (.inr rfl) hEp hNoFar hRec hEdscr⟩
  · -- the EL3 entry: an `EL3RouteTrap` call.
    have hIb : ExecInvW W sX before := execInvW_of_same ht same.1 same.2.1 same.2.2.1
    have hTwx : _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get before.regs) = 1#1 ∨
        _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get before.regs) = 1#1 := by
      rw [same.1]
      cases event
      · exact Or.inr htw
      · exact Or.inl htw
    exact hT before (.takeException EL3 rec t.regs._PC 0) hIb
      (Or.inr ⟨rfl, Or.inl ⟨hKind, by rw [same.1]; exact h3, hTwx⟩, Or.inl hKindLive, hNoPa, hNoFar, hNoFarC⟩)


end
end IsaWitness.Std.Cycle.Proof
