/-
af2 (H1), fresh tree. The plain-WFI walk generalized over `Is`, and `hintWfiCallT_runOK2`.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3WaitHintBase
import all IsaWitness.Std.Cycle.Proof.S3WaitHintBase
import all IsaWitness.Std.Cycle.Proof.S3WaitHint
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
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

private theorem wfiStepEl3G_runOK2P {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfiStepEl3P timeout u) := by
  rcases bit1_cases (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwi1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3P
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_runP false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = false := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
    have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFI u = .ok () (wfxTrapCheckState EL3 u) := by
      simpa [wfxTypePlain, hT3] using hC3
    refine runOK2_bind_ok hC3ok ?_
    have hS3 := wfxTrapCheckState_same EL3 u
    obtain ⟨t, ht, hIt⟩ := hWI _ (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) timeout
    rw [ht]; exact (runOK2_ok () t).2 hIt
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwi1B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwi1]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ cfg.noAArch32Above, hEL3]
    unfold wfiStepEl3P
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine runOK2_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_runP false EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = true := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwi1B]
    have hS3 := wfxTrapCheckState_same EL3 u
    have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
    obtain ⟨e, final, hTrap, hR⟩ := wfxEl3_err hEl3 false hIc (hasEL3_of_execInvW hIc)
      (by simp only [Bool.false_eq_true, ite_false]; rw [hS3.1]; exact hTwi1)
    simp only [Bool.false_eq_true, ite_false] at hTrap
    have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFI u = .error e final := by
      simpa [wfxTypePlain, hT3, hTrap] using hC3
    refine runOK2_bind_errG hC3err ?_
    exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) (runOK2_is_mono hIs hR)

private theorem wfiTailTimedG_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfiTailTimedP timeout u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfiTailTimedP
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  simp only [hEL0, beq_self_eq_true, ↓reduceIte]
  have hC1 := checkWfxTrapTimed_runP false EL1 u cfg (.inl rfl)
  have hS1 := wfxTrapCheckState_same EL1 u
  cases hT1 : wfxTrapControl false EL1 u.regs
  · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFI u = .ok () (wfxTrapCheckState EL1 u) := by
      simpa [wfxTypePlain, hT1] using hC1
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
      exact wfiStepEl3G_runOK2P hWd hIs hWE hWI hClr (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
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
        have hC2 := checkWfxTrapTimed_runP false EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
        cases hT2 : wfxTrapControl false EL2 q3.regs
        · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFI q3 = .ok () (wfxTrapCheckState EL2 q3) := by
            simpa [wfxTypePlain, hT2] using hC2
          refine runOK2_bind_ok hC2ok ?_
          have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          exact wfiStepEl3G_runOK2P hWd hIs hWE hWI hClr (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
            hEl3 timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
          have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI4 false (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFI q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypePlain, hT2, hTrap] using hC2
          exact runOK2_bind_err hC2e ((runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3G_runOK2P hWd hIs hWE hWI hClr (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout
  · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI1 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFI u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypePlain, hT1, hTrap] using hC1
    exact runOK2_bind_err hC1e ((runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by unfold TimedWaitTaken; simpa [IsExceptionTaken] using Or.inr hDone⟩)

theorem hintWfiG_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFI timeout .WFxType_WFI u) := by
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
      exact wfiTailTimedG_runOK2P hW hWd hIs hWE hWI hClr ha64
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
        exact wfiTailTimedG_runOK2P hW hWd hIs hWE hWI hClr ha64
          (execInvW_of_same (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
          hEl3 timeout
      · simp only [↓reduceIte]
        exact runOK2_is_mono hIs <| endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
  · have hw7 : (do
        if ((← do InterruptPending ()) : Bool) then pure true
        else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false)) u =
        .ok true sample := by
      simp only [Bind.bind, EStateM.bind, hIrq, ↓reduceIte, pure, EStateM.pure]
    refine runOK2_bind_ok hw7 ?_
    simp only [↓reduceIte]
    exact runOK2_is_mono hIs <| endOfInstruction_runOK2 (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)

/-- **H1, plain `WFI`, terminal shape**. -/
theorem hintWfiCallT_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFI)).run u) :=
  runOK2_weaken_taken (fun _ => callTaken_of_timedWaitTaken)
    (hintWfiG_runOK2 (Is := ExecW sX) hW hWd (fun _ h => (execInv_iff.1 (execInvW_iff.1 h).1).1) (fun _ h to => waitForEvent_execW (execInv_iff.1 (execInvW_iff.1 h).1).1 to)
      (fun _ h to => waitForInterrupt_execW (execInv_iff.1 (execInvW_iff.1 h).1).1 to) (fun _ h => execW_clearEvent (execInv_iff.1 (execInvW_iff.1 h).1).1)
      ha64 hI hEl3 (Int.shiftl 1 64))

end

end IsaWitness.Std.Cycle.Proof
