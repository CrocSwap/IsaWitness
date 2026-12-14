/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3TimedWait.Core
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3TimedWait.Wfe

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Step.S3TimedWait

namespace IsaWitness.ModelIface.Step.S3TimedWait
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem pstate_get (r : Regs) : Register.PSTATE.get r = r.PSTATE := rfl

private theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by revert b; decide

private theorem hasEL3_of_execInvW {W : Footprint} {sX t : State} (h : ExecInvW W sX t) :
    hasEL3 t.regs = true := by
  have h1 := h.1.1.1.2.2.1
  exact (haveEL3_eq t.regs h.1.1.1.1.user.noAArch32Above).symm.trans h1

private theorem wfxEl3_err (hEd : EdscrPreserved12)
    {W : Footprint} {sX u : State} {Iw E : State → Prop}
    (hDone12 : WfxEl12Trace W sX E) (hEl3 : WfxEl3Callback W sX Iw E)
    (event : Bool) (hI : ExecInvW W sX u) (h3 : hasEL3 u.regs = true)
    (htw : if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1
           else _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) = 1#1) :
    ∃ e final, AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 u =
        .error e final ∧
      StepOK (ExecInvW W sX) Iw E
        (.error e final : EStateM.Result (Sail.Error exception) State Unit) := by
  have hCER := hI.1.1.1
  have hNo := wfxTrapTimed_noOk event EL3 u hCER.1.user.el0 hCER.1.user.aarch64
    hCER.1.user.noAArch32Above hCER.1.user.aa64el0 (by decide)
  have hR := wfxTrapTimed_el3_step hEd hI hDone12 hEl3 event h3 htw
  generalize AArch64_WFxTrap (if event then .WFxType_WFET else .WFxType_WFIT) EL3 u = r at hR hNo
  cases r with
  | ok v f => exact absurd rfl (hNo v f)
  | error e f => exact ⟨e, f, rfl, hR⟩

private theorem stepOK_bind_err_eq {α β : Type} {Is Iw E : State → Prop}
    {m : SailM α} {k : α → SailM β} {s t : State} {e : Sail.Error exception}
    (hm : m s = .error e t) (he : StepOK Is Iw E (.error e t : EStateM.Result _ _ β)) :
    StepOK Is Iw E ((m >>= k) s) := by
  change StepOK Is Iw E (EStateM.bind m k s)
  rw [EStateM.bind, hm]; exact he

private theorem wfiStepEl3_stepOK {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State}
    (hI : ExecInvW W sX u)
    (hEd : EdscrPreserved12) {Iw E : State → Prop}
    (hE : ∀ t, ExecInvW W sX t → E t) (hDone12 : WfxEl12Trace W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E) (timeout : Int) :
    StepOK (ExecInvW W sX) Iw E (wfiStepEl3 timeout u) := by
  rcases bit1_cases (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwi1
  · have ⟨⟨⟨hCER, ⟨hSync, _⟩, _, _, _, _⟩, _⟩, _⟩ := hI
    have hEL0 : u.regs.PSTATE.EL = EL0 := hCER.1.user.el0
    have hEL3 : hasEL3 u.regs = true := hasEL3_of_execInvW hI
    have hNoEl3B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ hCER.1.user.noAArch32Above, hEL3]
    unfold wfiStepEl3
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine stepOK_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_run false EL3 u hEL0 hCER.1.user.noAArch32Above
      hCER.1.user.aa64el0 (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = false := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
    have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL3 u) :=
      by
      simpa [wfxTypeTimed, hT3] using hC3
    refine stepOK_bind_ok hC3ok ?_
    have hS3 := wfxTrapCheckState_same EL3 u
    obtain ⟨t, ht, hIt⟩ := waitForInterrupt_execInvW hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1
      hS3.2.2.1) timeout
    rw [ht]; exact hIt
  · have ⟨⟨⟨hCER, ⟨hSync, _⟩, _, _, _, _⟩, _⟩, _⟩ := hI
    have hEL0 : u.regs.PSTATE.EL = EL0 := hCER.1.user.el0
    have hEL3 : hasEL3 u.regs = true := hasEL3_of_execInvW hI
    have hTwi1B : (_get_SCR_EL3_Type_TWI (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwi1]; rfl
    have hQEL3 : HaveEL EL3 u = .ok true u := by
      rw [IsaWitness.Std.Regime.haveEL_run, haveEL3_eq _ hCER.1.user.noAArch32Above, hEL3]
    unfold wfiStepEl3
    have hw18 : (do
        if ((← do HaveEL EL3) : Bool) then
          (do let w ← readReg Register.PSTATE; pure (w.EL != EL3 : Bool))
        else pure false) u = .ok true u := by
      change (EStateM.bind (HaveEL EL3) _) u = _; rw [EStateM.bind, hQEL3]
      simp only [↓reduceIte, Bind.bind, EStateM.bind, PreSail.readReg_apply, pstate_get, hEL0,
        show (EL0 != EL3) = true from rfl, pure, EStateM.pure]
    refine stepOK_bind_ok hw18 ?_
    simp only [↓reduceIte]
    have hC3 := checkWfxTrapTimed_run false EL3 u hEL0 hCER.1.user.noAArch32Above
      hCER.1.user.aa64el0 (.inr (.inr ⟨rfl, hEL3⟩))
    have hT3 : wfxTrapControl false EL3 u.regs = true := by
      simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
        show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwi1B]
    have hS3 := wfxTrapCheckState_same EL3 u
    have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1
      hS3.2.2.1
    obtain ⟨e, final, hTrap, hR⟩ := wfxEl3_err hEd hDone12 hEl3 false hIc (hasEL3_of_execInvW hIc)
      (by simp only [Bool.false_eq_true, ite_false]; rw [hS3.1]; exact hTwi1)
    simp only [Bool.false_eq_true, ite_false] at hTrap
    have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFIT u = .error e final := by
      simpa [wfxTypeTimed, hT3, hTrap] using hC3
    refine stepOK_bind_err_eq hC3err ?_
    exact hR

private theorem wfiTailTimed_stepOK {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State}
    (hI : ExecInvW W sX u)
    (hEd : EdscrPreserved12) {Iw E : State → Prop}
    (hE : ∀ t, ExecInvW W sX t → E t) (hDone12 : WfxEl12Trace W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E) (timeout : Int) :
    StepOK (ExecInvW W sX) Iw E (wfiTailTimed timeout u) := by
  have ⟨⟨⟨hCER, ⟨hSync, _⟩, _, _, _, _⟩, _⟩, _⟩ := hI
  have hEL0 : u.regs.PSTATE.EL = EL0 := hCER.1.user.el0
  unfold wfiTailTimed
  refine stepOK_bind_ok (a := u.regs.PSTATE) (t := u) rfl ?_
  simp only [hEL0, beq_self_eq_true, ↓reduceIte]
  have hC1 := checkWfxTrapTimed_run false EL1 u hEL0 hCER.1.user.noAArch32Above hCER.1.user.aa64el0
    (.inl rfl)
  have hS1 := wfxTrapCheckState_same EL1 u
  cases hT1 : wfxTrapControl false EL1 u.regs
  · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u = .ok () (wfxTrapCheckState EL1 u) :=
      by
      simpa [wfxTypeTimed, hT1] using hC1
    refine stepOK_bind_ok hC1ok ?_
    let q1 := wfxTrapCheckState EL1 u
    have hq1r : q1.regs = u.regs := hS1.1
    have hQ1EL0 : (Register.PSTATE.get q1.regs).EL = EL0 := hq1r.symm ▸ hEL0
    have hEl2Run := el2Query_run q1 (hS1.1.symm ▸ hCER.1.user.noAArch32Above) (hS1.1.symm ▸
      hCER.1.user.aa64el0)
    let q2 := BtiStep.bumpsState (el2Sites q1.regs) q1
    have hS2 : Drive.Same u q2 := by
      have hb := bumpsState_same (el2Sites q1.regs) q1
      exact ⟨hb.1.trans hS1.1, hb.2.1.trans hS1.2.1, hb.2.2.1.trans hS1.2.2.1, hb.2.2.2.trans
        hS1.2.2.2⟩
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
      refine stepOK_bind_ok hw15 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiStepEl3_stepOK hWd hWait (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
        hEd hE hDone12 hEl3 timeout
    · have hHostRun := isInHost_run q2 (hS2.1.symm ▸ hEL0) (hS2.1.symm ▸ hCER.1.user.noAArch32Above)
        (hS2.1.symm ▸ hCER.1.user.aa64el0)
      let q3 := BtiStep.bumpsState (hostSites q2.regs) q2
      have hS3 : Drive.Same u q3 := by
        have hb := bumpsState_same (hostSites q2.regs) q2
        exact ⟨hb.1.trans hS2.1, hb.2.1.trans hS2.2.1, hb.2.2.1.trans hS2.2.2.1, hb.2.2.2.trans
          hS2.2.2.2⟩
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
      refine stepOK_bind_ok hw15 ?_
      cases hH : hostAt q2.regs
      · simp only [Bool.not_false, ↓reduceIte]
        have hC2 := checkWfxTrapTimed_run false EL2 q3 (hS3.1.symm ▸ hEL0) (hS3.1.symm ▸
          hCER.1.user.noAArch32Above) (hS3.1.symm ▸ hCER.1.user.aa64el0) (.inr (.inl ⟨rfl,
          hS3.1.symm ▸ hEn⟩))
        cases hT2 : wfxTrapControl false EL2 q3.regs
        · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 = .ok () (wfxTrapCheckState EL2
            q3) := by
            simpa [wfxTypeTimed, hT2] using hC2
          refine stepOK_bind_ok hC2ok ?_
          have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans
              hS3.2.2.2⟩
          exact wfiStepEl3_stepOK hWd hWait (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
            hEd hE hDone12 hEl3 timeout
        · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
            have hs := wfxTrapCheckState_same EL2 q3
            exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans
              hS3.2.2.2⟩
          have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
          obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_el12_done hEd hI4 hDone12 false (.inr ⟨rfl,
            hS4.1.symm ▸ hEn⟩)
          have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFIT q3 =
              .error (.User (.Error_ExceptionTaken ())) final := by
            simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT2, hTrap]
              using hC2
          exact stepOK_bind_err_eq hC2e ⟨by decide, by simpa [IsExceptionTaken] using hDone⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact wfiStepEl3_stepOK hWd hWait (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEd hE hDone12 hEl3 timeout
  · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
    obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_el12_done hEd hI1 hDone12 false (.inl rfl)
    have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFIT u =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [Bool.false_eq_true, ite_false] at hTrap; simpa [wfxTypeTimed, hT1, hTrap] using hC1
    exact stepOK_bind_err_eq hC1e ⟨by decide, by simpa [IsExceptionTaken] using hDone⟩

theorem hintWfiTimedE3_stepOK {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W) {sX u : State}
    (hI : ExecInvW W sX u)
    (hEd : EdscrPreserved12) {Iw E : State → Prop}
    (hE : ∀ t, ExecInvW W sX t → E t) (hDone12 : WfxEl12Trace W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E) (timeout : Int) :
    StepOK (ExecInvW W sX) Iw E
      (Hint_WFI timeout .WFxType_WFIT u) := by
  have ⟨⟨⟨hCER, ⟨hSync, _⟩, _, _, _, _⟩, _⟩, _⟩ := hI
  have hNoTme : featureAt u.regs .FEAT_TME = false := hSync.2.1
  obtain ⟨pending, sample, hIrq, hSampleSame⟩ := interruptPending_same u hCER.1.user.el0
    hCER.1.user.noAArch32Above hCER.1.user.aa64el0
  unfold Hint_WFI
  have hw2 : (HaveTME () >>= fun b => if b then (do let w ← readReg Register.TSTATE; pure (w.depth
    >b 0 : Bool))
      else pure false) u = .ok false u := by
    simp only [Bind.bind, EStateM.bind, HaveTME, feature_run, hNoTme, Bool.false_eq_true,
      ↓reduceIte,
      pure, EStateM.pure]
  refine stepOK_bind_ok hw2 ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pending
  · cases hFt : featureAt u.regs .FEAT_WFxT
    · have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do
            if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout
            else pure false)) u =
          .ok false sample := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, pure, EStateM.pure]
      refine stepOK_bind_ok hw7 ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfiTailTimed_stepOK hWd hWait
        (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1 hSampleSame.2.2.1)
        hEd hE hDone12 hEl3 timeout
    · obtain ⟨elapsed, hTimeout⟩ : ∃ b, LocalTimeoutEvent timeout sample = .ok b (bumpState 8
        sample) := ⟨_, rfl⟩
      have hw7 : (do
          if ((← do InterruptPending ()) : Bool) then pure true
          else (do
            if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout
            else pure false)) u =
          .ok elapsed (bumpState 8 sample) := by
        simp only [Bind.bind, EStateM.bind, hIrq, Bool.false_eq_true, ↓reduceIte, HaveFeatWFxT,
          feature_run, hSampleSame.1, hFt, hTimeout]
      refine stepOK_bind_ok hw7 ?_
      cases elapsed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact wfiTailTimed_stepOK hWd hWait
          (execInvW_of_same (v := bumpState 8 sample) hI hSampleSame.1 hSampleSame.2.1
            hSampleSame.2.2.1)
          hEd hE hDone12 hEl3 timeout
      · simp only [↓reduceIte]
        exact endOfInstruction_stepOK (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1
          hSampleSame.2.2.1) hE
  · have hw7 : (do
        if ((← do InterruptPending ()) : Bool) then pure true
        else (do if ((← do HaveFeatWFxT ()) : Bool) then LocalTimeoutEvent timeout else pure false))
          u =
        .ok true sample := by
      simp only [Bind.bind, EStateM.bind, hIrq, ↓reduceIte, pure, EStateM.pure]
    refine stepOK_bind_ok hw7 ?_
    simp only [↓reduceIte]
    exact endOfInstruction_stepOK (execInvW_of_same hI hSampleSame.1 hSampleSame.2.1
      hSampleSame.2.2.1) hE

theorem timedWait_trace (hEd : EdscrPreserved12)
    {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W)
    {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u)
    (hE : ∀ t, ExecInvW W sX t → E t)
    (hDone12 : WfxEl12Trace W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E)
    (tw : TimedWait) :
    StepOK (ExecInvW W sX) Iw E ((Call.userSys (.timedWait tw)).run u) := by
  cases tw with
  | event timeout =>
    exact hintWfeTimedE3_stepOK hWd hWait hI hEd hE hDone12 hEl3 timeout.toNat
  | interrupt timeout =>
    exact hintWfiTimedE3_stepOK hWd hWait hI hEd hE hDone12 hEl3 timeout.toNat

theorem timedWait_el3_step_pf (hEd : EdscrPreserved12)
    {W : Footprint} (hWd : W.Pairwise Exception.Disj)
    (hWait : ∀ l ∈ waitStateLocsTW, l ∈ W)
    {sX u : State} {Iw E : State → Prop}
    (hI : ExecInvW W sX u)
    (hE : ∀ t, ExecInvW W sX t → E t)
    (hDone12 : WfxEl12Done W sX E)
    (hEl3 : WfxEl3Callback W sX Iw E)
    (tw : TimedWait) :
    StepOK (ExecInvW W sX) Iw E ((Call.userSys (.timedWait tw)).run u) := by
  exact timedWait_trace hEd hWd hWait hI hE
    (fun hi kind regs mem tags lvl el en receipt ed _ _ =>
      hDone12 hi kind regs mem tags lvl el en receipt ed) hEl3 tw

end IsaWitness.ModelIface.Step.S3TimedWait
