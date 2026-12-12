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
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

public import IsaWitness.Std.Cycle.Proof.TimedWalkX
import all IsaWitness.Std.Cycle.Proof.TimedWalkX

/-!
# Timed WFIT walk, generic (burn-5, pipeline A40 timedWait)

The WFIT walk of `S3TimedWaitEl3` generalized as in `TimedWalkX`.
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

private theorem wfiStepEl3_runOK2TX {W : Footprint} {sX u : IsaWitness.Std.State} {I Iw E : IsaWitness.Std.State → Prop}
    (hX : ∀ t, I t → ExecInvW W sX t)
    (hSm : ∀ {t v : IsaWitness.Std.State}, I t → v.regs = t.regs → v.mem = t.mem → v.tags = t.tags → I v)
    (hK12 : WfxTrap12T I E) (hK3 : WfxTrap3T I Iw E) (hEnd : ∀ t, I t → RunOK2 I Iw E (EndOfInstruction () t))
    (hWE : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ I t')
    (hWI : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ I t')
    (hClr : ∀ t, I t → I { t with regs := Register.EventRegister.set 0#1 t.regs })
    (hI : I u)  (timeout : Int) :
    RunOK2 I Iw E (wfiStepEl3 timeout u) := by
  rcases bit1_casesT (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwi1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 (hX _ hI)).1).1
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
    obtain ⟨t, ht, hIt⟩ := hWI _ (hSm hI hS3.1 hS3.2.1 hS3.2.2.1) timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 (hX _ hI)).1).1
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
    have hIc : I (wfxTrapCheckState EL3 u) := hSm hI hS3.1 hS3.2.1 hS3.2.2.1
    obtain ⟨e, final, hTrap, hR⟩ := hK3 false _ hIc (hasEL3_of_execInvWT (hX _ hIc))
      (by simp only [Bool.false_eq_true, ite_false]; rw [hS3.1]; exact hTwi1)
    simp only [Bool.false_eq_true, ite_false] at hTrap
    have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .error e final := by
      simpa [wfxTypeTimed, hT3, hTrap] using hC3
    refine runOK2_bind_errT hC3err ?_
    exact hR

private theorem wfiTailTimed_runOK2TX {W : Footprint} {sX u : IsaWitness.Std.State} {I Iw E : IsaWitness.Std.State → Prop}
    (hX : ∀ t, I t → ExecInvW W sX t)
    (hSm : ∀ {t v : IsaWitness.Std.State}, I t → v.regs = t.regs → v.mem = t.mem → v.tags = t.tags → I v)
    (hK12 : WfxTrap12T I E) (hK3 : WfxTrap3T I Iw E) (hEnd : ∀ t, I t → RunOK2 I Iw E (EndOfInstruction () t))
    (hWE : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ I t')
    (hWI : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ I t')
    (hClr : ∀ t, I t → I { t with regs := Register.EventRegister.set 0#1 t.regs })
    (hI : I u)  (timeout : Int) :
    RunOK2 I Iw E (wfiTailTimed timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 (hX _ hI)).1).1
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
      exact wfiStepEl3_runOK2TX hX hSm hK12 hK3 hEnd hWE hWI hClr (hSm hI hS2.1 hS2.2.1 hS2.2.2.1)
        timeout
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
          exact wfiStepEl3_runOK2TX hX hSm hK12 hK3 hEnd hWE hWI hClr (hSm hI hS4.1 hS4.2.1 hS4.2.2.1)
            timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          have hI4 := hSm hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := hK12 _ hI4 false (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT2, hTrap] using hC2
          exact runOK2_bind_err hC2e ((runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3_runOK2TX hX hSm hK12 hK3 hEnd hWE hWI hClr (hSm hI hS3.1 hS3.2.1 hS3.2.2.1)
          timeout
  · have hI1 := hSm hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := hK12 _ hI1 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
    exact runOK2_bind_err hC1e ((runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hDone⟩)

theorem hintWfiTimedX_runOK2 {W : Footprint} {sX u : IsaWitness.Std.State} {I Iw E : IsaWitness.Std.State → Prop}
    (hX : ∀ t, I t → ExecInvW W sX t)
    (hSm : ∀ {t v : IsaWitness.Std.State}, I t → v.regs = t.regs → v.mem = t.mem → v.tags = t.tags → I v)
    (hK12 : WfxTrap12T I E) (hK3 : WfxTrap3T I Iw E) (hEnd : ∀ t, I t → RunOK2 I Iw E (EndOfInstruction () t))
    (hWE : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ I t')
    (hWI : ∀ t, I t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ I t')
    (hClr : ∀ t, I t → I { t with regs := Register.EventRegister.set 0#1 t.regs })
    (hI : I u)  (timeout : Int) :
    RunOK2 I Iw E
      (Hint_WFI timeout .WFxType_WFIT u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 (hX _ hI)).1).1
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
      exact wfiTailTimed_runOK2TX hX hSm hK12 hK3 hEnd hWE hWI hClr
        (hSm hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
        timeout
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
        exact wfiTailTimed_runOK2TX hX hSm hK12 hK3 hEnd hWE hWI hClr
          (hSm (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
          timeout
      · simp only [↓reduceIte]
        exact hEnd _ (hSm hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
  · have hw7 : (do
        if ((← do InterruptPending ()) : Bool) then pure true
        else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
        .ok true sample := by
      simp only [Bind.bind, EStateM.bind, hIrq, ↓reduceIte, pure, EStateM.pure]
    refine runOK2_bind_ok hw7 ?_
    simp only [↓reduceIte]
    exact hEnd _ (hSm hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)

end

end IsaWitness.Std.Cycle.Proof
