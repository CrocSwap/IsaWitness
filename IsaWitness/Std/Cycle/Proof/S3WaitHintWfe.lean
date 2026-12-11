/-
af2 (H1), fresh tree. The plain-WFE walk of S3WaitHint generalized over the normal-result invariant `Is`
(hypotheses `hIs` / `hWE` / `hWI` / `hClr`), and the terminal instance `hintWfeCallT_runOK2` (no wait premise).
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

private theorem wfeFinishG_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hEl3 : WfxEl3Trap W sX) (timeout : Int)
    (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true) ∨
      (tel = EL3 ∧ _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) = 1#1)) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfeFinishP timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeFinishP
  cases tr
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht, hIt⟩ := hWE _ hI timeout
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
      · exact wfeTrapDelay_same3 u
    refine runOK2_bind_ok hDel ?_
    obtain ⟨w25, hWait25⟩ : ∃ b, WaitForEventUntilDelay de d q1 = .ok b (bumpState 8 q1) := ⟨_, rfl⟩
    refine runOK2_bind_ok hWait25 ?_
    have hIq2 : ExecInvW W sX (bumpState 8 q1) :=
      execInvW_of_same hI hSame1.1 hSame1.2.1 hSame1.2.2.1
    cases w25
    · simp only [Bool.not_false, ↓reduceIte]
      have hQ : (bumpState 8 q1).regs = u.regs := hSame1.1
      obtain ⟨e, final, hTrap, hR⟩ : ∃ e final, AArch64_WFxTrap (if true then .WFxType_WFE else .WFxType_WFI) tel
          (bumpState 8 q1) = .error e final ∧ RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
            (.error e final : EStateM.Result (Sail.Error exception) IsaWitness.Std.State Unit) := by
        rcases hTel rfl with h1 | h2 | ⟨rfl, hTwe⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTakenP hW ha64 hIq2 true (Or.inl h1)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · obtain ⟨f, h, hd⟩ := wfxTrapTimed_excTakenP hW ha64 hIq2 true (Or.inr ⟨h2.1, by rw [hQ]; exact h2.2⟩)
          exact ⟨_, f, h, (runOK2_user _ f).2 ⟨by simp [AllowedExc, IsExceptionTaken],
            by simpa [IsExceptionTaken] using hd⟩⟩
        · exact wfxEl3_err hEl3 true hIq2 (hasEL3_of_execInvW hIq2) (by simp only [ite_true]; rw [hQ]; exact hTwe)
      simp only [ite_true] at hTrap; rw [hTrap]
      exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) (runOK2_is_mono hIs hR)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
      exact (runOK2_ok () _).2 (hIs _ hIq2)

private theorem wfeStepEl3G_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl3P timeout tel tr u) := by
  rcases bit1_cases (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs)) with hNoEl3 | hTwe1
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hNoEl3B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = false := by
      rw [hNoEl3]; rfl
    unfold wfeStepEl3P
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
      · have hC3 := checkWfxTrapTimed_runP true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = false := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hNoEl3B]
        have hC3ok : AArch64_CheckForWFxTrap EL3 .WFxType_WFE u = .ok () (wfxTrapCheckState EL3 u) := by
          simpa [wfxTypePlain, hT3] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (tel, false) (wfxTrapCheckState EL3 u) := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3ok, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        have hS3 := wfxTrapCheckState_same EL3 u
        exact wfeFinishG_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1) hEl3
          timeout tel false (fun h => by cases h)
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, false) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hNoEl3B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinishG_runOK2P hW hWd hIs hWE hWI hClr ha64 hI hEl3 timeout EL3 false (fun h => by cases h)
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinishG_runOK2P hW hWd hIs hWE hWI hClr ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
  · obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
    have cfg := execConfig_of_ready hExec hSync
    have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
    have hEL3 : hasEL3 u.regs = true := (haveEL3_eq u.regs cfg.noAArch32Above).symm.trans hExec.2.2.1
    have hTwe1B : (_get_SCR_EL3_Type_TWE (Register.SCR_EL3.get u.regs) == 1#1) = true := by
      rw [hTwe1]; rfl
    unfold wfeStepEl3P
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
      · have hC3 := checkWfxTrapTimed_runP true EL3 u cfg (.inr (.inr ⟨rfl, hEL3⟩))
        have hT3 : wfxTrapControl true EL3 u.regs = true := by
          simp only [wfxTrapControl, show (EL3 = EL1) = false from by decide,
            show (EL3 = EL2) = false from by decide, Bool.false_eq_true, ↓reduceIte, hTwe1B]
        have hS3 := wfxTrapCheckState_same EL3 u
        have hIc : ExecInvW W sX (wfxTrapCheckState EL3 u) := execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1
        obtain ⟨e, final, hTrap, hR⟩ := wfxEl3_err hEl3 true hIc (hasEL3_of_execInvW hIc)
          (by simp only [ite_true]; rw [hS3.1]; exact hTwe1)
        simp only [ite_true] at hTrap
        have hC3err : AArch64_CheckForWFxTrap EL3 .WFxType_WFE u = .error e final := by
          simpa [wfxTypePlain, hT3, hTrap] using hC3
        have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .error e final := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            Bool.false_eq_true, hC3err]
        refine runOK2_bind_errG hStep ?_
        exact runOK2_weaken_taken (fun _ hd => by unfold TimedWaitTaken; exact Or.inr hd) (runOK2_is_mono hIs hR)
      · have hStep : (do
            if true then
              (do let w20 ← HaveTWEDExt ()
                  if w20 then
                    (do let w21 ← readReg Register.SCR_EL3
                        pure (EL3, (_get_SCR_EL3_Type_TWE w21 == 1#1 : Bool)))
                  else (do AArch64_CheckForWFxTrap EL3 .WFxType_WFE; pure (tel, false)))
            else pure (tel, false)) u = .ok (EL3, true) u := by
          simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hTw,
            PreSail.readReg_apply, hTwe1B, pure, EStateM.pure]
        refine runOK2_bind_ok hStep ?_
        exact wfeFinishG_runOK2P hW hWd hIs hWE hWI hClr ha64 hI hEl3 timeout EL3 true (fun _ => Or.inr (Or.inr ⟨rfl, hTwe1⟩))
    · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
      refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
      exact wfeFinishG_runOK2P hW hWd hIs hWE hWI hClr ha64 hI hEl3 timeout tel true
        (fun h => (hTel h).elim Or.inl (fun h2 => Or.inr (Or.inl h2)))

private theorem wfeStepEl2G_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (tel : BitVec 2) (tr : Bool)
    (hTel : tr = true → tel = EL1 ∨ (tel = EL2 ∧ el2At u.regs = true)) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfeStepEl2P timeout tel tr u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeStepEl2P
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
      exact wfeStepEl3G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS2.1 hS2.2.1 hS2.2.2.1)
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
        · have hC2 := checkWfxTrapTimed_runP true EL2 q3 (hS3.1.symm ▸ cfg) (.inr (.inl ⟨rfl, hS3.1.symm ▸ hEn⟩))
          cases hT2 : wfxTrapControl true EL2 q3.regs
          · have hC2ok : AArch64_CheckForWFxTrap EL2 .WFxType_WFE q3 = .ok () (wfxTrapCheckState EL2 q3) := by
              simpa [wfxTypePlain, hT2] using hC2
            have hStep : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
                else pure (tel, false)) q3 = .ok (tel, false) (wfxTrapCheckState EL2 q3) := by
              simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
                Bool.false_eq_true, hC2ok, pure, EStateM.pure]
            refine runOK2_bind_ok hStep ?_
            have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            exact wfeStepEl3G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1)
              hEl3 timeout tel false (fun h => by cases h)
          · have hS4 : Drive.Same u (wfxTrapCheckState EL2 q3) := by
              have hs := wfxTrapCheckState_same EL2 q3
              exact ⟨hs.1.trans hS3.1, hs.2.1.trans hS3.2.1, hs.2.2.1.trans hS3.2.2.1, hs.2.2.2.trans hS3.2.2.2⟩
            have hI4 := execInvW_of_same hI hS4.1 hS4.2.1 hS4.2.2.1
            obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI4 true (.inr ⟨rfl, hS4.1.symm ▸ hEn⟩)
            have hC2e : AArch64_CheckForWFxTrap EL2 .WFxType_WFE q3 =
                .error (.User (.Error_ExceptionTaken ())) final := by
              simp only [ite_true] at hTrap; simpa [wfxTypePlain, hT2, hTrap] using hC2
            have hErr : (do
                if true then
                  (do let w14 ← HaveTWEDExt ()
                      if w14 then
                        (do let w15 ← readReg Register.HCR_EL2
                            pure (EL2, (_get_HCR_EL2_Type_TWE w15 == 1#1 : Bool)))
                      else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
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
                    else (do AArch64_CheckForWFxTrap EL2 .WFxType_WFE; pure (tel, false)))
              else pure (tel, false)) q3 =
              .ok (EL2, (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1 : Bool)) q3 := by
            simp only [↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run, hS3.1, hTw,
              PreSail.readReg_apply, pure, EStateM.pure]
          refine runOK2_bind_ok hStep ?_
          exact wfeStepEl3G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
            hEl3 timeout EL2 (_get_HCR_EL2_Type_TWE (Register.HCR_EL2.get u.regs) == 1#1)
            (fun _ => .inr ⟨rfl, hS3.1.symm ▸ hEn⟩)
      · simp only [Bool.not_true]
        refine runOK2_bind_ok (v := (tel, false)) (t := q3) rfl ?_
        exact wfeStepEl3G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS3.1 hS3.2.1 hS3.2.2.1)
          hEl3 timeout tel false (fun h => by cases h)
  · refine runOK2_bind_ok (v := false) (t := u) rfl ?_
    refine runOK2_bind_ok (v := (tel, true)) (t := u) rfl ?_
    exact wfeStepEl3G_runOK2P hW hWd hIs hWE hWI hClr ha64 hI hEl3 timeout tel true hTel

private theorem wfeTailTimedG_runOK2P {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX)
    (timeout : Int) (seed : BitVec 2) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX) (wfeTailTimedP timeout seed u) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hEL0 : u.regs.PSTATE.EL = EL0 := cfg.el0
  unfold wfeTailTimedP
  refine runOK2_bind_ok (v := u.regs.PSTATE) (t := u) rfl ?_
  cases hTw : featureAt u.regs .FEAT_TWED
  · have hC1 := checkWfxTrapTimed_runP true EL1 u cfg (.inl rfl)
    have hS1 := wfxTrapCheckState_same EL1 u
    cases hT1 : wfxTrapControl true EL1 u.regs
    · have hC1ok : AArch64_CheckForWFxTrap EL1 .WFxType_WFE u = .ok () (wfxTrapCheckState EL1 u) := by
        simpa [wfxTypePlain, hT1] using hC1
      have hStep : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
          else pure (seed, false)) u = .ok (seed, false) (wfxTrapCheckState EL1 u) := by
        simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
          hTw, Bool.false_eq_true, hC1ok, pure, EStateM.pure]
      refine runOK2_bind_ok hStep ?_
      exact wfeStepEl2G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
        hEl3 timeout seed false (fun h => by cases h)
    · have hI1 := execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1
      obtain ⟨final, hTrap, hDone⟩ := wfxTrapTimed_excTakenP hW ha64 hI1 true (.inl rfl)
      have hC1e : AArch64_CheckForWFxTrap EL1 .WFxType_WFE u =
          .error (.User (.Error_ExceptionTaken ())) final := by
        simp only [ite_true] at hTrap; simpa [wfxTypePlain, hT1, hTrap] using hC1
      have hErr : (do
          if ((u.regs.PSTATE.EL == EL0) : Bool) then
            (do let w5 ← HaveTWEDExt ()
                if w5 then
                  (do let sctlr ← SCTLR_read__1 ()
                      pure (EL1, (_get_SCTLRType_nTWE sctlr == 0#1 : Bool)))
                else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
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
              else (do AArch64_CheckForWFxTrap EL1 .WFxType_WFE; pure (seed, false)))
        else pure (seed, false)) u =
        .ok (EL1, (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1 : Bool)) u1 := by
      simp only [hEL0, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, HaveTWEDExt, feature_run,
        hTw, hSctlr, pure, EStateM.pure, u1]
    refine runOK2_bind_ok hStep ?_
    exact wfeStepEl2G_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same hI hS1.1 hS1.2.1 hS1.2.2.1)
      hEl3 timeout EL1 (_get_SCTLRType_nTWE (LdstKit.sctlr0 u.regs) == 0#1) (fun _ => .inl rfl)

theorem hintWfeG_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} {Is : IsaWitness.Std.State → Prop} (hIs : ∀ t, ExecInvW W sX t → Is t)
    (hWE : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForEvent timeout t = .ok () t' ∧ Is t')
    (hWI : ∀ t, ExecInvW W sX t → ∀ timeout : Int, ∃ t', WaitForInterrupt timeout t = .ok () t' ∧ Is t')
    (hClr : ∀ t, ExecInvW W sX t → Is { t with regs := Register.EventRegister.set 0#1 t.regs })
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) (timeout : Int) :
    RunOK2 Is (ExecW sX) (TimedWaitTaken W sX)
      (Hint_WFE timeout .WFxType_WFE u) := by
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
      exact wfeTailTimedG_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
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
        exact wfeTailTimedG_runOK2P hW hWd hIs hWE hWI hClr ha64 (execInvW_of_same (v := m) hId rfl rfl rfl) hEl3 timeout seed
      · simp only [↓reduceIte]
        exact runOK2_is_mono hIs <| endOfInstruction_runOK2 (execInvW_of_same hId rfl rfl rfl)
  · simp only [↓reduceIte, ClearEventRegister, PreSail.writeReg_apply]
    exact (runOK2_ok () _).2 (hClr _ hId)

/-- **H1, plain `WFE`, terminal shape**: no wait premise; normal results keep `ExecW sX`. -/
theorem hintWfeCallT_runOK2 {W : Footprint} (hW : WriteFpOK W) (hWd : W.Pairwise Exception.Disj)
    {sX u : IsaWitness.Std.State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u)
    (hEl3 : WfxEl3Trap W sX) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.userSys (.hint .SystemHintOp_WFE)).run u) :=
  runOK2_weaken_taken (fun _ => callTaken_of_timedWaitTaken)
    (hintWfeG_runOK2 (Is := ExecW sX) hW hWd (fun _ h => (execInv_iff.1 (execInvW_iff.1 h).1).1) (fun _ h to => waitForEvent_execW (execInv_iff.1 (execInvW_iff.1 h).1).1 to)
      (fun _ h to => waitForInterrupt_execW (execInv_iff.1 (execInvW_iff.1 h).1).1 to) (fun _ h => execW_clearEvent (execInv_iff.1 (execInvW_iff.1 h).1).1)
      ha64 hI hEl3 (Int.shiftl 1 64))

end

end IsaWitness.Std.Cycle.Proof
