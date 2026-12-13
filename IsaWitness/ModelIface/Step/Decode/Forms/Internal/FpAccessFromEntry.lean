/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessNoME
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 10000
theorem same_compose {s t u : State} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem fpAccessEdge_of_sourceTraps (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (trap : ∀ el t, Same s t →
      (el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) →
      ∃ out, AArch64_AdvSIMDFPAccessTrap el t = .error (.User (.Error_ExceptionTaken ())) out) :
    FpAccessEdge s := by
  have trapOk (el : BitVec 2) (t : State) (same : Same s t)
      (target : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
      NoME (fpTrap el).run t ∧ NoSee ((fpTrap el).run t) := by
    obtain ⟨out, actual⟩ := trap el t same target
    have exactOutcome := (fpTrap_result el t).trans actual
    refine ⟨noME_iff.2 ?_, by rw [exactOutcome]; rfl⟩
    intro err finish h
    rw [exactOutcome] at h
    cases h
    exact ⟨_, rfl⟩
  have done (t : State) : NoME Prog.done.run t ∧ NoSee (Prog.done.run t) :=
    ⟨noME_of_ok rfl, trivial⟩
  have el3 (t : State) (same : Same s t) :
      NoME (checkEL3 .done).run t ∧ NoSee ((checkEL3 .done).run t) := by
    cases active : hasEL3 s.regs && el3TrapEnabled s.regs
    · have equality : (checkEL3 .done).run t = Prog.done.run t := by
        simp only [checkEL3, testRegs, Prog.run_test, same.1, active, Bool.false_eq_true,
                   ↓reduceIte]
      exact outcomes_of_eq equality (done t)
    · have present : hasEL3 s.regs = true := (Bool.and_eq_true_iff.1 active).1
      cases priority : el3TrapUndefined s.regs
      · have equality : (checkEL3 .done).run t = (fpTrap EL3).run t := by
          simp only [checkEL3, testRegs, Prog.run_test, same.1, active, priority,
                     Bool.false_eq_true, ↓reduceIte]
        exact outcomes_of_eq equality (trapOk EL3 t same (.inr (.inr ⟨rfl, present⟩)))
      · have equality : (checkEL3 .done).run t =
            (Prog.raise (fun _ => .Error_Undefined ())).run t := by
          simp only [checkEL3, testRegs, Prog.run_test, same.1, active, priority, ↓reduceIte]
        exact outcomes_of_eq equality (undefinedProgram_noME t)
  have cptr (t : State) (same : Same s t) :
      NoME (checkCptr .done).run t ∧ NoSee ((checkCptr .done).run t) := by
    let u := BtiStep.bumpsState (el2Sites t.regs) t
    have step : Same t u := same_of_bumps [] (el2Sites t.regs) t
    have frame := same_compose same step
    have check : (checkCptr .done).run t = (afterEL2Query .done (el2At t.regs)).run u :=
      askEL2_run _ _
    apply outcomes_of_eq check
    cases enabled : el2At s.regs
    · have select : (afterEL2Query .done (el2At t.regs)).run u = (checkEL3 .done).run u := by
        simp only [same.1, enabled, afterEL2Query, Bool.false_eq_true, ↓reduceIte]
      exact outcomes_of_eq select (el3 u frame)
    · have level : EL2 = EL1 ∨ (EL2 = EL2 ∧ el2At s.regs = true) ∨
        (EL2 = EL3 ∧ hasEL3 s.regs = true) :=
        .inr (.inl ⟨rfl, enabled⟩)
      have bumped : Same s (bumpState 2416 u) := frame
      cases chooseFpen : el2TrapUsesFpen s.regs
      · cases tfp : el2TrapTfp s.regs
        · have select : (afterEL2Query .done (el2At t.regs)).run u = (checkEL3 .done).run u := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, tfp, Bool.false_eq_true]
          exact outcomes_of_eq select (el3 u frame)
        · have select : (afterEL2Query .done (el2At t.regs)).run u = (fpTrap EL2).run u := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, tfp, Bool.false_eq_true]
          exact outcomes_of_eq select (trapOk EL2 u frame level)
      · cases fpen : el2TrapFpenDisabled s.regs
        · have select : (afterEL2Query .done (el2At t.regs)).run u =
              (checkEL3 .done).run (bumpState 2416 u) := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, fpen, Bool.false_eq_true, Prog.run_bump, Regime.bump_regs]
          exact outcomes_of_eq select (el3 _ bumped)
        · have select : (afterEL2Query .done (el2At t.regs)).run u =
              (fpTrap EL2).run (bumpState 2416 u) := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, fpen, Prog.run_bump, Regime.bump_regs]
          exact outcomes_of_eq select (trapOk EL2 _ bumped level)
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have frame : Same s t := same_of_bumps [] _ s
  have checked : NoME (checkFpen .done).run s ∧ NoSee ((checkFpen .done).run s) := by
    rw [checkFpen]
    apply outcomes_of_eq (askHost_run _ _)
    cases host : hostAt s.regs
    · have bumped : Same s (bumpState 2417 t) := frame
      cases fpen : el1FpenDisabled s.regs
      · have select : (Prog.bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr .done))).run
          t =
            (checkCptr .done).run (bumpState 2417 t) := by
          simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bump, testRegs, Prog.run_test,
            Regime.bump_regs, frame.1, fpen]
        exact outcomes_of_eq select (cptr _ bumped)
      · have select : (Prog.bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr .done))).run
          t =
            (fpTrap EL1).run (bumpState 2417 t) := by
          simp only [↓reduceIte, Prog.run_bump, testRegs, Prog.run_test,
            Regime.bump_regs, frame.1, fpen]
        exact outcomes_of_eq select (trapOk EL1 _ bumped (.inl rfl))
    · simpa only [host, ↓reduceIte] using cptr t frame
  have model := checkFpen_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  apply (fpAccessEdge_iff s).2
  have exactRun : AArch64_CheckFPEnabled () s = (checkFpen .done).run s := by
    rw [← model]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [EStateM.bind, h]
    | ok v t => cases v; simp only [EStateM.bind, h, Prog.run_done]
  exact outcomes_of_eq exactRun checked



/-- Inactive streaming leaves the checked FPen result as the actual
AdvSIMD access result, including when FPen takes an exception. -/
theorem advSimdAccessEdge_of_fpAccess (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (fp : FpAccessEdge s) (notStreaming : streaming s.regs = false) : AdvSimdAccessEdge s := by
  have result := (fpAccessEdge_iff s).1 fp
  cases h : AArch64_CheckFPEnabled () s with
  | ok v t =>
    cases v
    exact advSimdAccessEdge_of_fpEnabled s cfg ⟨t, h⟩ notStreaming
  | error err t =>
    have same := checkAdvSimd_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0
    rw [checkAdvSimd, ← checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0] at same
    have exactError : AArch64_CheckFPAdvSIMDEnabled () s = .error err t := by
      cases actual : AArch64_CheckFPAdvSIMDEnabled () s with
      | ok v u =>
        simp only [EStateM.bind, h, actual, Prog.run_done] at same
        cases same
      | error e u =>
        simp only [EStateM.bind, h, actual] at same
        exact same
    apply (advSimdAccessEdge_iff s).2
    exact outcomes_of_eq (exactError.trans h.symm) result


end IsaWitness.Std.UserView.Decode
end
