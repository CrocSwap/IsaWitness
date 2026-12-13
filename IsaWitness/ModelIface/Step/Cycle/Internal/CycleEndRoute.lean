/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.LowerSecurity
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The software-step tail succeeds below EL3 in the non-secure configuration,
including the real EL2-enabled query when the instruction has entered EL2. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception (elUsingA64 securityLowerNS)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace IsaWitness.Std.UserView.CycleEndRoute

private theorem debugRouteNS (s : State) (h32 : noAArch32Above s.regs) :
    Runs (DebugTargetFrom .SS_NonSecure) s
      (fun el t => (el = EL1 ∨ el = EL2) ∧ t.regs = s.regs) := by
  unfold DebugTargetFrom
  simp only [show (bne SecurityState.SS_NonSecure SecurityState.SS_Secure) = true from rfl,
    show (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false from rfl,
    ite_true, Bool.and_false]
  refine Runs.bind (Runs.bind (Runs.occLabel 650 fun l t f => ?_))
  refine ⟨_, t, rfl, ?_⟩
  refine Runs.bind (Runs.bind ⟨haveEL t.regs EL2, t, haveEL_run EL2 t, ?_⟩)
  have flag : Runs (if haveEL t.regs EL2 then pure true else pure false) t
      (fun b u => b = haveEL t.regs EL2 ∧ u = t) := by
    by_cases yes : haveEL t.regs EL2 = true
    · simp only [yes, ite_true]
      exact Runs.pure ⟨rfl, rfl⟩
    · simp only [yes, ite_false]
      exact Runs.pure ⟨by cases h : haveEL t.regs EL2 <;> simp_all, rfl⟩
  refine Runs.mono flag ?_
  intro haveEl queried fact
  obtain ⟨rfl, stableState⟩ := fact
  subst queried
  refine Runs.bind (Runs.mono (P := fun (_ : Bool) u => u.regs = s.regs) ?_ ?_)
  · apply Runs.ite
    · intro _
      obtain ⟨u, read, regs⟩ := elUsingA64 t EL2 (f.1.symm ▸ h32) el2_ne
      refine Runs.bind (x := ELUsingAArch32 EL2) ⟨false, u, read, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.bind ⟨Register.MDCR_EL2.get u.regs, u, rfl, ?_⟩
      simp only [pure_bind]
      apply Runs.ite
      · intro _
        exact Runs.pure (regs.trans f.1)
      · intro _
        exact Runs.bind ⟨Register.HCR_EL2.get u.regs, u, rfl, Runs.pure (regs.trans f.1)⟩
    · intro _
      exact Runs.pure f.1
  intro flagValue u same
  refine Runs.bind (Runs.bind (Runs.occLabel 651 fun l v draw => ?_))
  refine ⟨_, v, rfl, ?_⟩
  have stable := draw.1.trans same
  apply Runs.ite
  · intro _
    exact Runs.pure ⟨.inr rfl, stable⟩
  · intro _
    refine Runs.bind (Runs.bind ⟨haveEL v.regs EL3, v, haveEL_run EL3 v, ?_⟩)
    apply Runs.ite
    · intro _
      refine Runs.bind ⟨!haveAArch64 v.regs, v, ?_, ?_⟩
      · simp only [bind, EStateM.bind, haveAArch64_run, pure, EStateM.pure]
      · exact Runs.pure (Runs.pure ⟨.inl rfl, stable⟩)
    · intro _
      exact Runs.pure (Runs.pure ⟨.inl rfl, stable⟩)

/-- With software stepping disabled, the actual advance call succeeds without register updates. -/
theorem ssAdvance_off (s : State)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (lower : s.regs.PSTATE.EL ≠ EL3) (allowEL2 : s.regs.PSTATE.EL = EL2 → el2At s.regs = true)
    (disabled : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Runs (SSAdvance ()) s (fun _ t => t.regs = s.regs) := by
  have target : Runs (DebugTarget ()) s (fun el t => (el = EL1 ∨ el = EL2) ∧ t.regs = s.regs) := by
    unfold DebugTarget CurrentSecurityState
    refine Runs.bind (Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩)
    refine Runs.mono (securityLowerNS s _ noRme has3 ns h32 h64 lower allowEL2) fun acc t info => ?_
    obtain ⟨rfl, same⟩ := info
    exact Runs.mono (debugRouteNS t (same.symm ▸ h32)) fun _ _ fact => ⟨fact.1, fact.2.trans same⟩
  unfold SSAdvance
  refine Runs.bind (Runs.mono target fun el t info => ?_)
  have ne : el ≠ EL0 := by rcases info.1 with rfl | rfl <;> decide
  obtain ⟨u, eqRun, kept⟩ := elUsingA64 t el (info.2.symm ▸ h32) ne
  have same := kept.trans info.2
  refine Runs.bind (Runs.bind ⟨false, u, eqRun, ?_⟩)
  refine Runs.bind ⟨true, u, rfl, ?_⟩
  simp only [Bool.not_false, ite_true, Bool.false_eq_true, pure_bind]
  refine Runs.bind ⟨Register.MDSCR_EL1.get u.regs, u, rfl, ?_⟩
  have step : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1 := by
    rwa [same]
  simp only [step, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
  exact Runs.pure (Runs.bind ⟨false, u, rfl, Runs.pure same⟩)

private theorem securityEL3 (s : State) (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true) :
    Runs (SecurityStateAtEL EL3) s (fun sec t => sec = .SS_Secure ∧ t.regs = s.regs) := by
  let first := bumpState 503 s
  have same : first.regs = s.regs := rfl
  refine ⟨_, first, ?_, rfl, same⟩
  unfold SecurityStateAtEL SailME.run
  refine (runME_bind_ok (t' := first)
    (a := oracleChoiceSource.chooseAt (.bitvector 2) (nextLabel 503 s) first.choiceState)
        ?_).trans ?_
  · exact (bindME_ok (lift_ok _ _ _ _ (occLabel_run 503 s))).trans (lift_ok _ _ _ _ rfl)
  refine (runME_bind_ok (a := false) (t' := first) ?_).trans ?_
  · exact lift_ok _ _ _ _ (by simp only [HaveRME, feature_run, same, noRme])
  simp only [Bool.false_eq_true, ite_false]
  refine (runME_bind_ok (a := true) (t' := first) ?_).trans ?_
  · exact lift_ok _ _ _ _ (by simp only [Regime.haveEL_run, same, has3])
  rfl

private theorem debugRouteSecure (s : State) (h32 : noAArch32Above s.regs) :
    Runs (DebugTargetFrom .SS_Secure) s (fun el t => el ≠ EL0 ∧ t.regs = s.regs) := by
  unfold DebugTargetFrom
  simp only [show (bne SecurityState.SS_Secure SecurityState.SS_Secure) = false from rfl,
    show (SecurityState.SS_Secure == SecurityState.SS_Secure) = true from rfl,
    Bool.false_eq_true, ite_false, Bool.and_true]
  refine Runs.bind (Runs.bind (Runs.occLabel 650 fun l t f => ?_))
  refine ⟨_, t, rfl, ?_⟩
  have gate : Runs (do
      if (← HaveEL EL2) then
        if (← HaveSecureEL2Ext ()) then
          if (!(← HaveEL EL3)) then pure true
          else do
            let scr ← readReg Register.SCR_EL3
            pure (_get_SCR_EL3_Type_EEL2 scr == 1#1)
        else pure false
      else pure false : SailM Bool) t (fun _ u => u = t) := by
    refine Runs.bind (x := HaveEL EL2) ⟨haveEL t.regs EL2, t, Regime.haveEL_run EL2 t, ?_⟩
    apply Runs.ite
    · intro _
      refine Runs.bind (x := HaveSecureEL2Ext ()) ⟨featureAt t.regs .FEAT_SEL2, t, rfl, ?_⟩
      apply Runs.ite
      · intro _
        refine Runs.bind (x := HaveEL EL3) ⟨haveEL t.regs EL3, t, Regime.haveEL_run EL3 t, ?_⟩
        apply Runs.ite
        · intro _
          exact Runs.pure rfl
        · intro _
          exact Runs.bind ⟨Register.SCR_EL3.get t.regs, t, rfl, Runs.pure rfl⟩
      · intro _
        exact Runs.pure rfl
    · intro _
      exact Runs.pure rfl
  refine Runs.bind (Runs.mono gate ?_)
  intro available checked stableState
  subst checked
  refine Runs.bind (Runs.mono (P := fun (_ : Bool) u => u.regs = s.regs) ?_ ?_)
  · apply Runs.ite
    · intro _
      obtain ⟨u, read, regs⟩ := elUsingA64 t EL2 (f.1.symm ▸ h32) el2_ne
      refine Runs.bind (x := ELUsingAArch32 EL2) ⟨false, u, read, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.bind ⟨Register.MDCR_EL2.get u.regs, u, rfl, ?_⟩
      simp only [pure_bind]
      apply Runs.ite
      · intro _
        exact Runs.pure (regs.trans f.1)
      · intro _
        exact Runs.bind ⟨Register.HCR_EL2.get u.regs, u, rfl, Runs.pure (regs.trans f.1)⟩
    · intro _
      exact Runs.pure f.1
  intro flag u same
  refine Runs.bind (Runs.bind (Runs.occLabel 651 fun l v draw => ?_))
  refine ⟨_, v, rfl, ?_⟩
  have stable := draw.1.trans same
  apply Runs.ite
  · intro _
    exact Runs.pure ⟨el2_ne, stable⟩
  · intro _
    refine Runs.bind (Runs.bind ⟨haveEL v.regs EL3, v, Regime.haveEL_run EL3 v, ?_⟩)
    apply Runs.ite
    · intro _
      refine Runs.bind ⟨!haveAArch64 v.regs, v, ?_, ?_⟩
      · simp only [bind, EStateM.bind, haveAArch64_run, pure, EStateM.pure]
      · by_cases mode : (!haveAArch64 v.regs) = true
        · simp only [mode]
          exact Runs.pure (Runs.pure ⟨el3_ne, stable⟩)
        · simp only [mode]
          exact Runs.pure (Runs.pure ⟨(by decide : EL1 ≠ EL0), stable⟩)
    · intro _
      exact Runs.pure (Runs.pure ⟨(by decide : EL1 ≠ EL0), stable⟩)

private theorem ssAdvance_off_el3 (s : State)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true) (level : s.regs.PSTATE.EL = EL3)
    (h32 : noAArch32Above s.regs)
    (disabled : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Runs (SSAdvance ()) s (fun _ t => t.regs = s.regs) := by
  have target : Runs (DebugTarget ()) s (fun el t => el ≠ EL0 ∧ t.regs = s.regs) := by
    unfold DebugTarget CurrentSecurityState
    refine Runs.bind (Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩)
    change Runs (SecurityStateAtEL s.regs.PSTATE.EL) s
      (fun acc t => Runs (DebugTargetFrom acc) t (fun el u => el ≠ EL0 ∧ u.regs = s.regs))
    rw [level]
    refine Runs.mono (securityEL3 s noRme has3) fun acc t info => ?_
    obtain ⟨rfl, same⟩ := info
    exact Runs.mono (debugRouteSecure t (same.symm ▸ h32)) fun _ _ fact =>
        ⟨fact.1, fact.2.trans same⟩
  unfold SSAdvance
  refine Runs.bind (Runs.mono target fun el t info => ?_)
  obtain ⟨u, eqRun, kept⟩ := elUsingA64 t el (info.2.symm ▸ h32) info.1
  have same := kept.trans info.2
  refine Runs.bind (Runs.bind ⟨false, u, eqRun, ?_⟩)
  refine Runs.bind ⟨true, u, rfl, ?_⟩
  simp only [ite_true]
  refine Runs.bind ⟨Register.MDSCR_EL1.get u.regs, u, rfl, ?_⟩
  have step : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1 := by
    rwa [same]
  simp only [step, BitVec.reduceBEq]
  exact Runs.pure (Runs.bind ⟨false, u, rfl, Runs.pure same⟩)


/-- Disabled software-step bookkeeping succeeds at each supported exception level. -/
theorem ssAdvance_off_at (s : State)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (has3 : haveEL s.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (allowEL2 : s.regs.PSTATE.EL = EL2 → el2At s.regs = true)
    (disabled : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    Runs (SSAdvance ()) s (fun _ t => t.regs = s.regs) := by
  by_cases el3 : s.regs.PSTATE.EL = EL3
  · exact ssAdvance_off_el3 s noRme has3 el3 h32 disabled
  · exact ssAdvance_off s noRme has3 ns h32 h64 el3 allowEL2 disabled

end IsaWitness.Std.UserView.CycleEndRoute
end
