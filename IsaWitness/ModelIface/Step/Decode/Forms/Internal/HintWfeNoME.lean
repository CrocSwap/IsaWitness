/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxWait
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxWait
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxTrapEntry
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! EL0 WFE checks its event and timeout before the exact trap cascade when TWED is absent. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

def wfeTail (delay : Int) (target_el : BitVec 2) : SailM Unit :=
  do
    let trap : Bool := false
    let w__4 ← (( do readReg Register.PSTATE ) : SailM ProcState )
    let (target_el, trap) ← (( do
      if ((w__4.EL == EL0) : Bool)
      then
        (do
          let w__5 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
          if (w__5 : Bool)
          then
            (do
              let sctlr ← (( do (SCTLR_read__1 ()) ) : SailM SCTLRType )
              let trap : Bool := ((_get_SCTLRType_nTWE sctlr) == 0#1)
              let target_el : (BitVec 2) := EL1
              (pure ((target_el, trap))))
          else
            (do
              (AArch64_CheckForWFxTrap EL1 .WFxType_WFE)
              (pure ((target_el, trap)))))
      else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
    let w__13 ← (( do
      if ((← do
           if ((← do
                if (((! trap) : Bool) : Bool)
                then
                  (do
                    if ((← do
                         let w__6 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                         (pure (((w__6.EL == EL0) : Bool)))) : Bool)
                    then (pure true)
                    else
                      (do
                        let w__7 ← (( do readReg Register.PSTATE ) : SailM ProcState )
                        (pure (((w__7.EL == EL1) : Bool)))))
                else (pure false)) : Bool)
           then
             (do
               (EL2Enabled ()))
           else (pure false)) : Bool)
      then
        (do
          let w__12 ← (( do (IsInHost ()) ) : SailM Bool )
          (pure (((! w__12) : Bool))))
      else (pure false) ) : SailM Bool )
    let (target_el, trap) ← (( do
      if (w__13 : Bool)
      then
        (do
          let w__14 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
          if (w__14 : Bool)
          then
            (do
              let w__15 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
              let trap := (((_get_HCR_EL2_Type_TWE w__15) == 1#1) : Bool)
              let target_el : (BitVec 2) := EL2
              (pure ((target_el, trap))))
          else
            (do
              (AArch64_CheckForWFxTrap EL2 .WFxType_WFE)
              (pure ((target_el, trap)))))
      else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
    let w__19 ← (( do
      if ((← do
           if (((! trap) : Bool) : Bool)
           then
             (do
               (HaveEL EL3))
           else (pure false)) : Bool)
      then
        (do
          let w__18 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__18.EL != EL3) : Bool))))
      else (pure false) ) : SailM Bool )
    let (target_el, trap) ← (( do
      if (w__19 : Bool)
      then
        (do
          let w__20 ← (( do (HaveTWEDExt ()) ) : SailM Bool )
          if (w__20 : Bool)
          then
            (do
              let w__21 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
              let trap := (((_get_SCR_EL3_Type_TWE w__21) == 1#1) : Bool)
              let target_el : (BitVec 2) := EL3
              (pure ((target_el, trap))))
          else
            (do
              (AArch64_CheckForWFxTrap EL3 .WFxType_WFE)
              (pure ((target_el, trap)))))
      else (pure ((target_el, trap))) ) : SailM ((BitVec 2) × Bool) )
    let w__23 ← (( do
      if ((trap : Bool) : Bool)
      then
        (do
          let w__22 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          (pure (((w__22.EL != EL3) : Bool))))
      else (pure false) ) : SailM Bool )
    if (w__23 : Bool)
    then
      (do
        let w__24 ← (( do (WFETrapDelay target_el) ) : SailM (Bool × Int) )
        let (tup__0, tup__1) := (w__24 : (Bool × Int))
        let delay_enabled : Bool := tup__0
        let delay : Int := tup__1
        let delay : Int := delay
        let w__25 ← (( do (WaitForEventUntilDelay delay_enabled delay) ) : SailM Bool )
        if ((! w__25) : Bool)
        then
          (do
            (AArch64_WFxTrap .WFxType_WFE target_el))
        else (pure (())))
    else
      (do
        (WaitForEvent delay))

theorem wfeTail_eq (delay : Int) (seed : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (noTwed : featureAt s.regs .FEAT_TWED = false)
    (trap : WaitTrapEdge true s.regs) :
    wfeTail delay seed s = wfxCascade true delay s := by
  have kind : wfxType true = .WFxType_WFE := rfl
  have noDelay (t : State) (fold : t.regs = s.regs) : HaveTWEDExt () t = .ok false t := by
    simp only [HaveTWEDExt, feature_run, fold, noTwed]
  let u := wfxTrapCheckState EL1 s
  have chk1 := checkWfxTrap_run true EL1 s cfg (.inl rfl)
  have sameU : u.regs = s.regs := wfxTrapCheckState_regs _ _
  have p0 : (Register.PSTATE.get s.regs).EL = EL0 := cfg.el0
  have p1 : (Register.PSTATE.get u.regs).EL = EL0 := sameU.symm ▸ cfg.el0
  let v := BtiStep.bumpsState (el2Sites s.regs) u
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
  have check2 (enabled : el2At s.regs = true) := checkWfxTrap_run true EL2 z (sameZ.symm ▸ cfg)
    (.inr (.inl ⟨rfl, sameZ.symm ▸ enabled⟩))
  let mid := wfxTrapCheckState EL2 z
  have stable : mid.regs = s.regs := (wfxTrapCheckState_regs _ _).trans sameZ
  have p3 (t : State) (same : t.regs = s.regs) : (Register.PSTATE.get t.regs).EL = EL0 :=
    same.symm ▸ cfg.el0
  have has3 (t : State) (same : t.regs = s.regs) :
      HaveEL EL3 t = .ok (haveEL s.regs EL3) t := by rw [Regime.haveEL_run, same]
  have uDef : wfxTrapCheckState EL1 s = u := rfl
  have midDef : wfxTrapCheckState EL2 z = mid := rfl
  unfold wfeTail wfxCascade wfxAfterEL1
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, p0, beq_self_eq_true, ↓reduceIte,
    pure, EStateM.pure, noDelay s rfl, ← kind, chk1, uDef]
  cases trap1 : wfxTrapControl true EL1 s.regs
  · simp only [chk1, uDef, trap1, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
               PreSail.readReg_apply,
      p1, Bool.not_false, pure, EStateM.pure, beq_self_eq_true, en2]
    cases enabled : el2At s.regs
    · cases hv : haveEL s.regs EL3 <;>
        simp (config := {decide := true}) only [enabled, hv, Bool.false_eq_true, ↓reduceIte,
                                                Bind.bind,
          EStateM.bind, PreSail.readReg_apply, has3 v sameV, p3 v sameV, noDelay v sameV, pure,
          EStateM.pure, Prod.snd, Bool.not_false, waitAction]
      all_goals try rfl
      all_goals cases AArch64_CheckForWFxTrap EL3 (wfxType true) v <;> rfl
    · cases hosting : hostAt s.regs
      · simp only [enabled, ↓reduceIte, inHost, hosting, Bool.not_false, EStateM.pure,
          noDelay z sameZ, check2 enabled, midDef, Bind.bind, EStateM.bind, PreSail.readReg_apply]
        cases trap2 : wfxTrapControl true EL2 z.regs
        · cases hv : haveEL s.regs EL3 <;>
            simp (config := {decide := true}) only [check2 enabled, midDef, trap2, hv,
                                                    Bool.false_eq_true, ↓reduceIte,
              Bind.bind, EStateM.bind, PreSail.readReg_apply, has3 mid stable, p3 mid stable,
              noDelay mid stable, pure, EStateM.pure, Prod.snd, Bool.not_false, waitAction]
          all_goals try rfl
          all_goals cases AArch64_CheckForWFxTrap EL3 (wfxType true) mid <;> rfl
        · obtain ⟨finish, took⟩ := trap EL2 mid stable (.inr (.inl ⟨rfl, enabled⟩))
          simp only [check2 enabled, midDef, trap2, Bool.false_eq_true, ↓reduceIte, EStateM.bind,
                     took]
      · cases hv : haveEL s.regs EL3 <;>
          simp (config := {decide := true}) only [enabled, hv, inHost, hosting,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
                PreSail.readReg_apply,
            has3 z sameZ, p3 z sameZ, noDelay z sameZ, pure, EStateM.pure, Prod.snd, Bool.not_false,
                waitAction]
        all_goals try rfl
        all_goals cases AArch64_CheckForWFxTrap EL3 (wfxType true) z <;> rfl
  · obtain ⟨finish, took⟩ := trap EL1 u sameU (.inl rfl)
    simp only [chk1, uDef, trap1, Bool.false_eq_true, ↓reduceIte, EStateM.bind, took]


theorem hintWfe_noME (delay : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (noTwed : featureAt s.regs .FEAT_TWED = false)
    (trap : WaitTrapEdge true s.regs) :
    NoME (Hint_WFE delay .WFxType_WFE) s ∧ NoSee (Hint_WFE delay .WFxType_WFE s) := by
  let a := bumpState 730 s
  let b := bumpState 731 a
  let c := bumpState 732 b
  let d := bumpState 733 c
  have aDef : bumpState 730 s = a := rfl
  have bDef : bumpState 731 a = b := rfl
  have cDef : bumpState 732 b = c := rfl
  have dDef : bumpState 733 c = d := rfl
  obtain ⟨_, drawA⟩ : ∃ value, undefined_int_at (nextLabel 730 s) () a = .ok value a := ⟨_, rfl⟩
  obtain ⟨_, drawB⟩ : ∃ value, undefined_bool_at (nextLabel 731 a) () b = .ok value b := ⟨_, rfl⟩
  obtain ⟨_, drawC⟩ : ∃ value, undefined_SCTLRType (nextLabel 732 b) () c = .ok value c := ⟨_, rfl⟩
  obtain ⟨_, drawD⟩ : ∃ value, undefined_bool_at (nextLabel 733 c) () d = .ok value d := ⟨_, rfl⟩
  obtain ⟨elapsed, timeout⟩ := timeout_run d delay
  have feature : HaveFeatWFxT () d = .ok (featureAt s.regs .FEAT_WFxT) d := feature_run _ _
  have event : IsEventRegisterSet () d = .ok (Register.EventRegister.get s.regs == 1#1) d := rfl
  let start : SailM Unit := Hint_WFE delay .WFxType_WFE
  show NoME start s ∧ NoSee (start s)
  have skip (t : State) : NoME (EndOfInstruction ()) t ∧ NoSee (EndOfInstruction () t) :=
    outcomes_terminal rfl
  have clear : ∃ t, ClearEventRegister () d = .ok () t := ⟨_, rfl⟩
  obtain ⟨cleared, clearRun⟩ := clear
  cases set : (Register.EventRegister.get s.regs == 1#1)
  · let middle (t : State) := bumpState 734 t
    have nextBits (t : State) : ∃ v, undefined_bitvector_at (nextLabel 734 t) 2 (middle t) =
        .ok v (middle t) := ⟨_, rfl⟩
    have middleDef (t : State) : bumpState 734 t = middle t := rfl
    cases probe : featureAt s.regs .FEAT_WFxT
    · obtain ⟨seed, label734⟩ := nextBits d
      have tail := wfeTail_eq delay seed (middle d) cfg noTwed trap
      refine outcomes_of_eq ?_ (wfxCascade_noME true delay (middle d) cfg trap)
      rw [← tail]
      simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
        drawA, drawB, drawC, drawD, event, set, feature, probe, middleDef, label734,
        pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte, wfeTail]
    · cases ended : elapsed
      · obtain ⟨seed, label734⟩ := nextBits (bumpState 8 d)
        have tail := wfeTail_eq delay seed (middle (bumpState 8 d)) cfg noTwed trap
        refine outcomes_of_eq ?_ (wfxCascade_noME true delay (middle (bumpState 8 d)) cfg trap)
        rw [← tail]
        simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
          drawA, drawB, drawC, drawD, event, set, feature, probe, timeout, ended, middleDef,
              label734,
          pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte, wfeTail]
      · exact outcomes_of_eq (by simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run,
          aDef, bDef, cDef, dDef, drawA, drawB, drawC, drawD, event, set, feature, probe, timeout,
              ended,
          pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]) (skip (bumpState 8 d))
  · have actual : start s = .ok () cleared := by
      simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
        drawA, drawB, drawC, drawD, event, set, ↓reduceIte, clearRun]
    exact ⟨noME_of_ok actual, by rw [actual]; trivial⟩


end IsaWitness.Std.UserView.Decode
end
