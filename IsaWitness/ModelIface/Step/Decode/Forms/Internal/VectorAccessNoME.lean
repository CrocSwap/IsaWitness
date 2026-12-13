/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The ordinary EL0 host-side FPen check returns when its exact control gates
are open. The model's host, EL2, and CPTR reads still run. -/
theorem fpEnabled_returns_of_openHostControls (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (host : hostAt s.regs = true) (el2 : el2At s.regs = true)
    (usesFpen : el2TrapUsesFpen s.regs = true) (el2Open : el2TrapFpenDisabled s.regs = false)
    (el3Open : (hasEL3 s.regs && el3TrapEnabled s.regs) = false) :
    ∃ t, AArch64_CheckFPEnabled () s = .ok () t := by
  have checked : ∃ t, (checkFpen .done).run s = .ok () t := by
    simp only [checkFpen, askHost_run, host, ↓reduceIte, checkCptr, askEL2_run,
      BtiStep.bumpsState_regs, el2, afterEL2Query, testRegs, Prog.run_test,
      usesFpen, Prog.run_bump, Regime.bump_regs, el2Open, Bool.false_eq_true,
      checkEL3, el3Open, Prog.run_done]
    exact ⟨_, rfl⟩
  obtain ⟨finish, result⟩ := checked
  rw [← checkFpen_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0] at result
  cases h : AArch64_CheckFPEnabled () s with
  | ok u t => exact ⟨t, by cases u; rfl⟩
  | error err t =>
      simp only [EStateM.bind, h] at result
      cases result

/-- A normal FP-enable result and inactive streaming advance the actual
AdvSIMD access check. Neither check is replaced with a projected action. -/
theorem advSimdAccessEdge_of_fpEnabled (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (fpEnabled : ∃ t, AArch64_CheckFPEnabled () s = .ok () t)
    (notStreaming : streaming s.regs = false) : AdvSimdAccessEdge s := by
  obtain ⟨t, access⟩ := fpEnabled
  have regs := checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 access
  have doneRun : (checkAdvSimd .done).run s = .ok () t := by
    rw [checkAdvSimd, ← checkFpen_run _ _ cfg.el0 cfg.noAArch32Above cfg.aa64el0]
    simp only [EStateM.bind, access, checkStreaming, testRegs, Prog.run_test, regs,
      notStreaming, Bool.false_eq_true, ↓reduceIte, Prog.run_done]
  rw [← checkAdvSimd_run _ _ cfg.el0 cfg.noAArch32Above cfg.aa64el0] at doneRun
  apply (advSimdAccessEdge_iff s).2
  cases h : AArch64_CheckFPAdvSIMDEnabled () s with
  | ok u v =>
      cases u
      exact ⟨noME_of_ok h, by trivial⟩
  | error err v =>
      simp only [EStateM.bind, h] at doneRun
      cases doneRun

theorem fpCheck_of_simdCheck (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (advanced : AdvSimdAccessEdge s) :
    NoME (AArch64_CheckFPEnabled ()) s ∧ NoSee (AArch64_CheckFPEnabled () s) := by
  have checked := (advSimdAccessEdge_iff s).1 advanced
  cases fp : AArch64_CheckFPEnabled () s with
  | ok v t =>
      exact ⟨noME_of_ok fp, by trivial⟩
  | error e t =>
      have h := checkAdvSimd_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      rw [checkAdvSimd, ← checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0] at h
      simp only [EStateM.bind, fp] at h
      cases adv : AArch64_CheckFPAdvSIMDEnabled () s with
      | ok v u => simp [adv, Prog.run_done] at h
      | error e' u =>
          simp only [adv, EStateM.Result.error.injEq] at h
          have architectural := noME_iff.1 checked.1 e' u adv
          refine ⟨noME_iff.2 ?_, ?_⟩
          · intro err finish failed
            rw [fp] at failed
            cases failed
            exact h.1 ▸ architectural
          · rw [← h.1, ← h.2, ← adv]
            exact checked.2

theorem withAccess_noME (check next : SailM Unit) (s : State)
    (access : NoME check s ∧ NoSee (check s))
    (returns : ∀ t, ∃ u, next t = .ok () u) :
    NoME (EStateM.bind check (fun _ => next)) s ∧
      NoSee (EStateM.bind check (fun _ => next) s) := by
  cases actual : check s with
  | ok v t =>
      obtain ⟨u, h⟩ := returns t
      have outcome : EStateM.bind check (fun _ => next) s = .ok () u := by
        simp only [EStateM.bind, actual, h]
      exact ⟨noME_of_ok outcome, by rw [outcome]; trivial⟩
  | error e t =>
      have outcome : EStateM.bind check (fun _ => next) s = .error e t := by
        simp only [EStateM.bind, actual]
      refine ⟨noME_iff.2 ?_, ?_⟩
      · intro e' t' failed
        exact noME_iff.1 access.1 e' t' (actual.trans (outcome.symm.trans failed))
      · rw [outcome, ← actual]
        exact access.2

end IsaWitness.Std.UserView.Decode
end
