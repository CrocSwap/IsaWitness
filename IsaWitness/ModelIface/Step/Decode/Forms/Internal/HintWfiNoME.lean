/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxWait
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxInterrupt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxWait
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxTrapEntry
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! EL0 WFI checks its interrupt and timeout before the exact trap cascade. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def wfiTail (timeout : Int) : SailM Unit :=
  do
    let w__8 ← (( do readReg Register.PSTATE ) : SailM ProcState )
    if ((w__8.EL == EL0) : Bool)
    then
      (do
        (AArch64_CheckForWFxTrap EL1 .WFxType_WFI))
    else (pure (()))
    let w__15 ← (( do
      if ((← do
           if ((← do
                if ((← do
                     let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                     (pure (((w__9.EL == EL0) : Bool)))) : Bool)
                then (pure true)
                else
                  (do
                    let w__10 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                    (pure (((w__10.EL == EL1) : Bool))))) : Bool)
           then
             (do
               (EL2Enabled ()))
           else (pure false)) : Bool)
      then
        (do
          let w__14 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__14) : Bool))))
      else (pure false) ) : SailM Bool )
    if (w__15 : Bool)
    then
      (do
        (AArch64_CheckForWFxTrap EL2 .WFxType_WFI))
    else (pure (()))
    let w__18 ← (( do
      if ((← do
           (HaveEL EL3)) : Bool)
      then
        (do
          let w__17 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__17.EL != EL3) : Bool))))
      else (pure false) ) : SailM Bool )
    if (w__18 : Bool)
    then
      (do
        (AArch64_CheckForWFxTrap EL3 .WFxType_WFI))
    else (pure (()))
    (WaitForInterrupt timeout)

theorem wfiTail_eq (s : State) (timeout : Int) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (trap : WaitTrapEdge false s.regs) :
    wfiTail timeout s = wfxCascade false timeout s := by
  unfold wfiTail
  have type_eq : wfxType false = .WFxType_WFI := rfl
  let u := wfxTrapCheckState EL1 s
  have chk1 := checkWfxTrap_run false EL1 s cfg (.inl rfl)
  have sameU : u.regs = s.regs := wfxTrapCheckState_regs _ _
  have p0 : (Register.PSTATE.get s.regs).EL = EL0 := cfg.el0
  cases trap1 : wfxTrapControl false EL1 s.regs
  · simp only [wfxCascade, wfxAfterEL1, Bind.bind, EStateM.bind, PreSail.readReg_apply, p0,
      beq_self_eq_true, ↓reduceIte, pure, EStateM.pure, ← show wfxType false = .WFxType_WFI from
          rfl,
      chk1, trap1, Bool.false_eq_true, waitAction]
    let v := BtiStep.bumpsState (el2Sites s.regs) u
    have p1 : (Register.PSTATE.get u.regs).EL = EL0 := sameU.symm ▸ cfg.el0
    have en2 : EL2Enabled () u = .ok (el2At s.regs) v := by
      have observed := el2Query_run u (sameU.symm ▸ cfg.noAArch32Above) (sameU.symm ▸ cfg.aa64el0)
      simpa only [sameU] using observed
    have sameV : v.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameU
    let z := BtiStep.bumpsState (hostSites s.regs) v
    have inHost : IsInHost () v = .ok (hostAt s.regs) z := by
      have observed := isInHost_run v (sameV.symm ▸ cfg.el0) (sameV.symm ▸ cfg.noAArch32Above)
        (sameV.symm ▸ cfg.aa64el0)
      simpa only [sameV] using observed
    have sameZ : z.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameV
    have tail (t : State) (same : t.regs = s.regs) :
        (do let check ← (do
               if ← HaveEL EL3 then
                 let p ← readReg Register.PSTATE
                 pure (p.EL != EL3)
               else pure false : SailM Bool)
            if check then AArch64_CheckForWFxTrap EL3 .WFxType_WFI
            WaitForInterrupt timeout : SailM Unit) t =
          (do if ← HaveEL EL3 then AArch64_CheckForWFxTrap EL3 .WFxType_WFI
              WaitForInterrupt timeout : SailM Unit) t := by
      have el : (Register.PSTATE.get t.regs).EL = EL0 := same.symm ▸ cfg.el0
      have h := Regime.haveEL_run EL3 t
      cases e3 : haveEL t.regs EL3 <;>
        simp (config := {decide := true}) only [Bind.bind, EStateM.bind, h, e3,
          PreSail.readReg_apply, el, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]
    cases enabled : el2At s.regs
    · exact (by simpa only [u, p1, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, en2, enabled, Bool.false_eq_true, pure, EStateM.pure, type_eq]
            using tail v sameV)
    · cases host : hostAt s.regs
      · have check2 := checkWfxTrap_run false EL2 z (sameZ.symm ▸ cfg)
          (.inr (.inl ⟨rfl, sameZ.symm ▸ enabled⟩))
        let mid := wfxTrapCheckState EL2 z
        have stable : mid.regs = s.regs := (wfxTrapCheckState_regs _ _).trans sameZ
        cases trap2 : wfxTrapControl false EL2 z.regs
        · simpa only [u, p1, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
            PreSail.readReg_apply, en2, enabled, inHost, host, Bool.not_false, pure, EStateM.pure,
            ← type_eq, check2, trap2, Bool.false_eq_true] using tail mid stable
        · obtain ⟨finish, took⟩ := trap EL2 mid stable (.inr (.inl ⟨rfl, enabled⟩))
          simp only [u, p1, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
                     PreSail.readReg_apply,
            en2, enabled, inHost, host, Bool.not_false, pure, EStateM.pure, ← type_eq, check2,
                trap2, took, mid]
      · simpa only [u, p1, beq_self_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          PreSail.readReg_apply, en2, enabled, inHost, host, Bool.not_true, Bool.false_eq_true,
              pure,
          EStateM.pure, type_eq] using tail z sameZ
  · obtain ⟨finish, took⟩ := trap EL1 u sameU (.inl rfl)
    have tookCut : AArch64_WFxTrap (wfxType false) EL1 (wfxTrapCheckState EL1 s) =
        .error (.User (.Error_ExceptionTaken ())) finish := took
    simp only [wfxCascade, Bind.bind, EStateM.bind, PreSail.readReg_apply, p0, beq_self_eq_true,
               ↓reduceIte,
      pure, EStateM.pure, ← show wfxType false = .WFxType_WFI from rfl, chk1, trap1, tookCut]



theorem hintWfi_noME (timeout : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (noTme : featureAt s.regs .FEAT_TME = false)
    (trap : WaitTrapEdge false s.regs) :
    NoME (Hint_WFI timeout .WFxType_WFI) s ∧ NoSee (Hint_WFI timeout .WFxType_WFI s) := by
  obtain ⟨pending, sample, irqRun, held⟩ := interruptPending_runs s cfg
  obtain ⟨elapsed, tRun⟩ := timeout_run sample timeout
  have feat : HaveFeatWFxT () sample = .ok (featureAt s.regs .FEAT_WFxT) sample := by
    rw [HaveFeatWFxT, feature_run, held]
  have quiet (t : State) (stable : t.regs = s.regs) :
      NoME (wfiTail timeout) t ∧ NoSee (wfiTail timeout t) :=
    outcomes_of_eq (wfiTail_eq t timeout (stable.symm ▸ cfg) (stable.symm ▸ trap))
      (wfxCascade_noME false timeout t (stable.symm ▸ cfg) (stable.symm ▸ trap))
  have skip (t : State) : NoME (EndOfInstruction ()) t ∧ NoSee (EndOfInstruction () t) :=
    outcomes_terminal rfl
  cases irq : pending
  · cases hasTimeout : featureAt s.regs .FEAT_WFxT
    · exact outcomes_of_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq, feat,
        hasTimeout, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
            wfiTail])
        (quiet sample held)
    · cases timeoutReached : elapsed
      · exact outcomes_of_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq,
                                            feat,
          hasTimeout, tRun, timeoutReached, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure, wfiTail]) (quiet (bumpState 8 sample) held)
      · exact outcomes_of_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq,
                                            feat,
          hasTimeout, tRun, timeoutReached, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]) (skip (bumpState 8 sample))
  · exact outcomes_of_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]) (skip sample)


end IsaWitness.Std.UserView.Decode
end
