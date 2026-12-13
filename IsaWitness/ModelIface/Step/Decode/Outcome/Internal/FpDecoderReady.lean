/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessFromEntry
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.FpAccessFromEntry
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Actual FP-access verdicts carried into the decoder's execution and epilogue phases. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def DecoderOutcome {α : Type} (action : SailM α) (s : State) : Prop :=
  AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady
      (action s)

theorem decoderOutcome_of_eq {α : Type} {p q : SailM α} {s t : State}
    (actual : p s = q t) (body : DecoderOutcome q t) : DecoderOutcome p s := by
  obtain ⟨se, clean, phase⟩ := body
  exact ⟨fun b u forbidden => se b u (actual.symm.trans forbidden),
    actual.symm ▸ clean, actual.symm ▸ phase⟩

theorem fpAccessReady_of_sourceTraps (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s)
    (trap : ∀ el t, Same s t →
      (el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) →
      ∃ out, AArch64_AdvSIMDFPAccessTrap el t = .error (.User (.Error_ExceptionTaken ())) out ∧
          CycleEpilogueReady out) :
    DecoderOutcome (AArch64_CheckFPEnabled ()) s := by
  have trapOk (el : BitVec 2) (t : State) (same : Same s t)
      (target : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
      DecoderOutcome (fpTrap el).run t := by
    obtain ⟨out, actual, epilogue⟩ := trap el t same target
    exact cycleDecodeOutcome_of_taken ((fpTrap_result el t).trans actual) epilogue
  have done (t : State) (same : Same s t) : DecoderOutcome Prog.done.run t :=
    cycleDecodeOutcome_of_ok rfl (cycleExecReady_sameRegs same.1 phase)
  have el3 (t : State) (same : Same s t) :
      DecoderOutcome (checkEL3 .done).run t := by
    cases active : hasEL3 s.regs && el3TrapEnabled s.regs
    · have equality : (checkEL3 .done).run t = Prog.done.run t := by
        simp only [checkEL3, testRegs, Prog.run_test, same.1, active, Bool.false_eq_true,
                   ↓reduceIte]
      exact decoderOutcome_of_eq equality (done t same)
    · have present : hasEL3 s.regs = true := (Bool.and_eq_true_iff.1 active).1
      cases priority : el3TrapUndefined s.regs
      · have equality : (checkEL3 .done).run t = (fpTrap EL3).run t := by
          simp only [checkEL3, testRegs, Prog.run_test, same.1, active, priority,
                     Bool.false_eq_true, ↓reduceIte]
        exact decoderOutcome_of_eq equality (trapOk EL3 t same (.inr (.inr ⟨rfl, present⟩)))
      · have equality : (checkEL3 .done).run t =
            (Prog.raise (fun _ => .Error_Undefined ())).run t := by
          simp only [checkEL3, testRegs, Prog.run_test, same.1, active, priority, ↓reduceIte]
        exact decoderOutcome_of_eq equality
            (cycleDecodeOutcome_of_undefined rfl (cycleExecReady_sameRegs same.1 phase))
  have cptr (t : State) (same : Same s t) :
      DecoderOutcome (checkCptr .done).run t := by
    let u := BtiStep.bumpsState (el2Sites t.regs) t
    have step : Same t u := same_of_bumps [] (el2Sites t.regs) t
    have frame := same_compose same step
    have check : (checkCptr .done).run t = (afterEL2Query .done (el2At t.regs)).run u :=
      askEL2_run _ _
    apply decoderOutcome_of_eq check
    cases enabled : el2At s.regs
    · have select : (afterEL2Query .done (el2At t.regs)).run u = (checkEL3 .done).run u := by
        simp only [same.1, enabled, afterEL2Query, Bool.false_eq_true, ↓reduceIte]
      exact decoderOutcome_of_eq select (el3 u frame)
    · have level : EL2 = EL1 ∨ (EL2 = EL2 ∧ el2At s.regs = true) ∨
        (EL2 = EL3 ∧ hasEL3 s.regs = true) :=
        .inr (.inl ⟨rfl, enabled⟩)
      have bumped : Same s (bumpState 2416 u) := frame
      cases chooseFpen : el2TrapUsesFpen s.regs
      · cases tfp : el2TrapTfp s.regs
        · have select : (afterEL2Query .done (el2At t.regs)).run u = (checkEL3 .done).run u := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, tfp, Bool.false_eq_true]
          exact decoderOutcome_of_eq select (el3 u frame)
        · have select : (afterEL2Query .done (el2At t.regs)).run u = (fpTrap EL2).run u := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, tfp, Bool.false_eq_true]
          exact decoderOutcome_of_eq select (trapOk EL2 u frame level)
      · cases fpen : el2TrapFpenDisabled s.regs
        · have select : (afterEL2Query .done (el2At t.regs)).run u =
              (checkEL3 .done).run (bumpState 2416 u) := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, fpen, Bool.false_eq_true, Prog.run_bump, Regime.bump_regs]
          exact decoderOutcome_of_eq select (el3 _ bumped)
        · have select : (afterEL2Query .done (el2At t.regs)).run u =
              (fpTrap EL2).run (bumpState 2416 u) := by
            simp only [same.1, enabled, afterEL2Query, ↓reduceIte, testRegs, Prog.run_test,
              frame.1, chooseFpen, fpen, Prog.run_bump, Regime.bump_regs]
          exact decoderOutcome_of_eq select (trapOk EL2 _ bumped level)
  let t := BtiStep.bumpsState (hostSites s.regs) s
  have frame : Same s t := same_of_bumps [] _ s
  have checked : DecoderOutcome (checkFpen .done).run s := by
    rw [checkFpen]
    apply decoderOutcome_of_eq (askHost_run _ _)
    cases host : hostAt s.regs
    · have bumped : Same s (bumpState 2417 t) := frame
      cases fpen : el1FpenDisabled s.regs
      · have select : (Prog.bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr .done))).run
          t =
            (checkCptr .done).run (bumpState 2417 t) := by
          simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bump, testRegs, Prog.run_test,
            Regime.bump_regs, frame.1, fpen]
        exact decoderOutcome_of_eq select (cptr _ bumped)
      · have select : (Prog.bump 2417 (testRegs el1FpenDisabled (fpTrap EL1) (checkCptr .done))).run
          t =
            (fpTrap EL1).run (bumpState 2417 t) := by
          simp only [↓reduceIte, Prog.run_bump, testRegs, Prog.run_test,
            Regime.bump_regs, frame.1, fpen]
        exact decoderOutcome_of_eq select (trapOk EL1 _ bumped (.inl rfl))
    · simpa only [host, ↓reduceIte] using cptr t frame
  have model := checkFpen_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have exactRun : AArch64_CheckFPEnabled () s = (checkFpen .done).run s := by
    rw [← model]
    cases h : AArch64_CheckFPEnabled () s with
    | error e t => simp only [EStateM.bind, h]
    | ok v t => cases v; simp only [EStateM.bind, h, Prog.run_done]
  exact decoderOutcome_of_eq exactRun checked




/-- On a model without streaming SIMD, the access check uses the exact scalar FP verdict. -/
theorem advSimdOutcome_of_fpOutcome (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (fp : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (notStreaming : streaming s.regs = false) :
    DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s := by
  have access := checkAdvSimd_run .done s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  rw [checkAdvSimd, ← checkFpen_run _ s cfg.el0 cfg.noAArch32Above cfg.aa64el0] at access
  have same : AArch64_CheckFPAdvSIMDEnabled () s = AArch64_CheckFPEnabled () s := by
    cases actual : AArch64_CheckFPAdvSIMDEnabled () s <;> cases checked : AArch64_CheckFPEnabled ()
        s
    all_goals
      first
        | simp only [EStateM.bind, actual, checked, Prog.run_done] at access; exact access
        | rename_i _ _ _ t
          have regs := checkFPEnabled_regs s _ cfg.el0 cfg.noAArch32Above cfg.aa64el0 (by
            have result := checked
            cases ‹Unit›
            exact result)
          simp only [EStateM.bind, actual, checked, checkStreaming, testRegs,
            Prog.run_test, regs, notStreaming, Bool.false_eq_true, ↓reduceIte,
                Prog.run_done] at access
          exact access
  exact decoderOutcome_of_eq same fp


end IsaWitness.Std.UserView.Decode
end
