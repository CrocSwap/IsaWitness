/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.PacAuthKeyPhase
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import IsaWitness.Chip.GB10.ReleaseBtiOutcome
import all IsaWitness.Chip.GB10.PacHintLiveness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Chip.Discharge
public import IsaWitness.Chip.GB10.PacAuthKeyLiveness
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacHintRetry
public import IsaWitness.Chip.GB10.PacVheWalk
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Chip.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem pacExecute_phase (keyA : Bool) (mode : PacHint.Mode) (s : State)
    (el0 : s.regs.PSTATE.EL = 0#2) (feat : featureAt s.regs .FEAT_PAuth = true)
    (auth : let p := PacHint.target mode s.regs
            let m := PacHint.modifier mode s.regs
            let action := if keyA then AuthIA p m false else AuthIB p m false
            ∃ final, (∃ value, action s = .ok value final ∧ CycleExecReady final) ∨
              (action s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final)) :
    DecoderOutcome (PacHint.execute keyA mode) s := by
  obtain ⟨final, returned | taken⟩ := auth
  · obtain ⟨value, ran, ready⟩ := returned
    let d := PacHint.destination mode
    have actual : PacHint.execute keyA mode s = .ok () {final with regs := PacHint.output d value final.regs} := by
      rw [PacHint.execute_run keyA mode s el0]
      cases keyA <;>
        simp only [PacHint.program, Prog.run_test, feat, ↓reduceIte, PacHint.enabled,
          Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
          Bool.false_eq_true, ↓reduceIte] at ran ⊢ <;> rw [ran] <;> rfl
    apply cycleDecodeOutcome_of_ok actual
    apply cycleExecReady_scalarFrames [.gpr d] final _ ready _ (by simp) (PacHint.output_frame d value)
    intro l member
    obtain rfl := List.mem_singleton.mp member
    exact .inr ⟨d, rfl⟩
  · obtain ⟨ran, epilogue⟩ := taken
    have actual : PacHint.execute keyA mode s = .error (.User (.Error_ExceptionTaken ())) final := by
      rw [PacHint.execute_run keyA mode s el0]
      cases keyA <;>
        simp only [PacHint.program, Prog.run_test, feat, ↓reduceIte, PacHint.enabled,
          Prog.run_peek, Prog.run_call, Call.run, PacOp.run, PacHint.key,
          Bool.false_eq_true, ↓reduceIte] at ran ⊢ <;> rw [ran] <;> rfl
    exact cycleDecodeOutcome_of_taken actual epilogue

private theorem pacAliasEnd_phase (s : State) (ready : UserReady Hint.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let after := BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
    DecoderOutcome (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())) after := by
  let after := BtiStep.bumpsState [4018] {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}
  let action := EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
  have regs : after.regs = Register.SEE.set Hint.form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have phaseT : CycleExecReady after := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regs (cycleExecReady_see s Hint.form.seeIndex phase)
  have user := ((cycleExecReady_iff after).1 phaseT).1.user
  have latchT : ThisInstrA64 after.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have matchT : MatchesChipFull gb10 after.regs := by rw [regs]; exact matched
  have finish : EndOfInstruction () after = .error (.User (.Error_ExceptionTaken ())) after := rfl
  change DecoderOutcome action after
  cases bti : featureAt after.regs .FEAT_BTI with
  | false =>
    have ran : action after = .error (.User (.Error_ExceptionTaken ())) after := by
      simp only [action, EStateM.bind, eod_off after bti, finish]
    exact cycleDecodeOutcome_of_taken ran (exec_to_end phaseT)
  | true =>
    have eod := eod_on_btc after bti user.aarch64 user.aa64el0
    have step := btc_run after bti user.aarch64 user.aa64el0
    cases fault : btiFault after with
    | false =>
      have ran : action after = .error (.User (.Error_ExceptionTaken ())) after := by
        simp only [action, EStateM.bind, eod, step, fault, Bool.false_eq_true, ↓reduceIte, finish]
      exact cycleDecodeOutcome_of_taken ran (exec_to_end phaseT)
    | true =>
      obtain ⟨u, taken, epilogue⟩ := gb10_branchTargetException_outcome (pcBits after) after phaseT latchT matchT
      have ran : action after = .error (.User (.Error_ExceptionTaken ())) u := by
        simp only [action, EStateM.bind, eod, step, fault, ↓reduceIte, bteAt_run, taken]
      exact cycleDecodeOutcome_of_taken ran epilogue

private theorem pacHint_selected_phase {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : Bool → F → Prog}
    (decodeEq : EodCases.DecodeEq form encode body [])
    (x : F) (s : State) (keyA : Bool) (mode : PacHint.Mode)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (selected : body (featureAt s.regs .FEAT_BTI) x = PacHint.body keyA (featureAt s.regs .FEAT_BTI) (some mode)) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have chip : MatchesChipCensus gb10 after.regs := by
    obtain ⟨core, m, imp, pa, pmu, debug, zero⟩ := shape.hardware
    exact ⟨core, m, imp, pa, pmu, debug, zero⟩
  have afterShape : VheWitnessShape after :=
    ⟨chip, shape.hcr, shape.tcr, shape.sctlr, shape.mair, shape.scr⟩
  have phaseT : CycleExecReady after := cycleExecReady_see s form.seeIndex phase
  have latchT : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have auth := gb10_authKey_vhe_phase keyA (PacHint.target mode after.regs) (PacHint.modifier mode after.regs)
    after phaseT latchT afterShape t1sz ((cycleExecReady_iff after).1 phaseT).2
  have feat : featureAt after.regs .FEAT_PAuth = true :=
    featureAt_of_commonFeature (matchesChip_of_full afterShape.hardware.full)
      (show gb10.commonFeature .FEAT_PAuth = some true from by decide)
  apply gb10_decoderOutcome_atPrefix (sites := []) (model := fun _ => PacHint.execute keyA mode)
    x s ready phase encoding shape.hardware.full (ordinaryDispatch decodeEq x s ready keyA mode selected)
  intro _ _
  exact pacExecute_phase keyA mode after user.el0 feat auth

/-- Cover the ordinary AUTIA paths and the exact invalid-selector HINT retry. -/
theorem gb10_autia_outcome {real : Type} [SailReal real] (x : Autia.Fields) (s : State)
    (ready : UserReady Autia.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    : DecoderOutcome (__DecodeExecute (real := real) .__A64 (Autia.encode x)) s := by
  cases selected : PacHint.select x.link x.second with
  | none =>
    obtain ⟨link, second⟩ := pacHintNone selected
    rcases x with ⟨l, b⟩
    dsimp at link second
    subst l
    subst b
    have dispatch := autiaAlias_exact (real := real) s ready ((cycleExecReady_iff s).1 phase).1.off
    exact decoderOutcome_of_eq dispatch (pacAliasEnd_phase s (hintReady ready (by decide)) phase encoding shape.hardware.full)
  | some mode =>
    refine pacHint_selected_phase Autia.decode_eq x s true mode ready phase encoding shape t1sz ?_
    simp only [Autia.body, selected]


/-- Cover the ordinary AUTIB paths and the exact invalid-selector HINT retry. -/
theorem gb10_autib_outcome {real : Type} [SailReal real] (x : Autib.Fields) (s : State)
    (ready : UserReady Autib.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    : DecoderOutcome (__DecodeExecute (real := real) .__A64 (Autib.encode x)) s := by
  cases selected : PacHint.select x.link x.second with
  | none =>
    obtain ⟨link, second⟩ := pacHintNone selected
    rcases x with ⟨l, b⟩
    dsimp at link second
    subst l
    subst b
    have dispatch := autibAlias_exact (real := real) s ready ((cycleExecReady_iff s).1 phase).1.off
    exact decoderOutcome_of_eq dispatch (pacAliasEnd_phase s (hintReady ready (by decide)) phase encoding shape.hardware.full)
  | some mode =>
    refine pacHint_selected_phase Autib.decode_eq x s false mode ready phase encoding shape t1sz ?_
    simp only [Autib.body, selected]


end IsaWitness.Chip.GB10
end
