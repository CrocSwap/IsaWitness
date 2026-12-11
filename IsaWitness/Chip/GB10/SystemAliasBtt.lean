/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.HintDecodeLiveness
public import IsaWitness.Chip.GB10.MsrImmediateLiveness
public import IsaWitness.Chip.GB10.PacHintLiveness
public import IsaWitness.Std.UserView.Decode.SysReg.Defs.SystemAliasBttCatalogue
import all IsaWitness.Chip.GB10.HintDecodeLiveness
import all IsaWitness.Chip.GB10.HintWaitLiveness
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Chip.GB10.MsrImmediateLiveness
import all IsaWitness.Chip.GB10.PacHintLiveness
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfeNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfiNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Chip
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private theorem gb10_pacProgram_noSee {form : Form} (s : State) (keyA : Bool) (mode : PacHint.Mode)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    NoSee ((PacHint.program keyA mode).run {s with regs := Register.SEE.set form.seeIndex s.regs}) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have chip : MatchesChipCensus gb10 after.regs := by
    obtain ⟨core, m, imp, pa, pmu, debug, zero⟩ := shape.hardware
    exact ⟨core, m, imp, pa, pmu, debug, zero⟩
  have afterShape : VheWitnessShape after := ⟨chip, shape.hcr, shape.tcr, shape.sctlr, shape.mair, shape.scr⟩
  have auth := gb10_authKey_vhe_outcome keyA (PacHint.target mode after.regs)
    (PacHint.modifier mode after.regs) after user (show haltedAt s.regs = false from haltedAt_of_off off)
    (catchQuiet_of_off s s off (same_refl' s))
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) afterShape t1sz ns
  have feat : featureAt after.regs .FEAT_PAuth = true :=
    featureAt_of_commonFeature (matchesChip_of_full afterShape.hardware.full)
      (show gb10.commonFeature .FEAT_PAuth = some true from by decide)
  change NoSee ((PacHint.program keyA mode).run after)
  rw [← PacHint.execute_run keyA mode after user.el0]
  obtain ⟨t, normal | taken⟩ := pacExecute_outcomes keyA mode after user.el0 feat auth
  · rw [normal]; trivial
  · rw [taken]; rfl

theorem gb10_autia_btt {real : Type} [SailReal real] (x : Autia.Fields) (s : State)
    (ready : UserReady Autia.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Autia.encode x)) s :=
  autia_btt x s ready step step.off
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding shape.hardware.full)
    (fun mode _ => gb10_pacProgram_noSee s true mode ready step.off encoding shape t1sz ns)

theorem gb10_autib_btt {real : Type} [SailReal real] (x : Autib.Fields) (s : State)
    (ready : UserReady Autib.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Autib.encode x)) s :=
  autib_btt x s ready step step.off
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding shape.hardware.full)
    (fun mode _ => gb10_pacProgram_noSee s false mode ready step.off encoding shape t1sz ns)

private theorem gb10_msrImmediateBody_noSee (x : MsrImmediate.Fields) (s : State)
    (ready : UserReady MsrImmediate.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    NoSee ((do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}) := by
  let after : State := {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off step.off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s step.off (same_refl' s)
  have latch : ThisInstrA64 after.regs := (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding))
  have checked := msrImmediateBody_checked x after user halted quiet latch matched
  exact (eodBind_noME after (ReadyBtiStep.preparedConfig ready _ [])
    (gb10_takenBtiEdge_of_matches [] s ready step.off encoding matched) _
      ⟨checked.1, checked.2.1⟩).2

theorem gb10_msrImmediate_btt {real : Type} [SailReal real] (x : MsrImmediate.Fields) (s : State)
    (ready : UserReady MsrImmediate.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (MsrImmediate.encode x)) s :=
  msrImmediate_btt x s ready step step.off (fun _ => gb10_msrImmediateBody_noSee x s ready step encoding matched)

private theorem gb10_compatibleBranch_taken (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
    TakenBtiEdge {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs} := by
  let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  have user : Debug.UserCtx u := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have quiet : CatchQuiet u := by
    have source := catchQuiet_of_off s s step.off ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact source
  have latch : ThisInstrA64 u.regs :=
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chip : MatchesChipFull gb10 u.regs := matched
  have halted : haltedAt s.regs = false := haltedAt_of_off step.off
  apply (takenBtiEdge_iff u).2
  intro _ _
  obtain ⟨finish, actual⟩ := gb10_branchTargetException_taken (pcBits u) u user
    halted quiet latch chip
  exact ⟨.Error_ExceptionTaken (), finish, actual, rfl⟩

theorem gb10_bti_btt {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BTI.encode x)) s :=
  bti_btt x s ready step step.off (gb10_compatibleBranch_taken x s ready step encoding matched)

private theorem gb10_hintCall_noSee (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoSee (execute_aarch64_instrs_system_hints op
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs})) := by
  let t := hintRetryState s
  change ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoSee (execute_aarch64_instrs_system_hints op t)
  have configuration : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ [4018]
  have user : Debug.UserCtx t := by
    obtain ⟨el, nrw, upper, sec, lower, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el, nrw, upper, sec, lower, pmu⟩
  have running : haltedAt t.regs = false := haltedAt_of_off (s := s) step.off
  have quiet : CatchQuiet t := by
    have ordinary := catchQuiet_of_off s s step.off ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact ordinary
  have before := thisInstrA64_iff.mp encoding
  have after : t.regs.__ThisInstrEnc = s.regs.__ThisInstrEnc := rfl
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.mpr (by rw [after]; exact before)
  have chip : MatchesChipFull gb10 t.regs := matched
  have noTwed : featureAt t.regs .FEAT_TWED = false :=
    featureAt_of_commonFeature (matchesChip_of_full chip) (by decide)
  intro op selected
  rcases hint_call_kind selected with rfl | rfl | rfl
  · exact (hintWfe_noME _ t configuration noTwed
      (gb10_waitTrapEdge true t configuration user running quiet latch chip)).2
  · exact (hintWfi_noME _ t configuration (gb10_no_tme chip)
      (gb10_waitTrapEdge false t configuration user running quiet latch chip)).2
  · exact (sevlLeaf_noME t).2

theorem gb10_hint_btt {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s :=
  hint_btt x s ready step step.off
    (gb10_takenBtiEdge_of_matches [4018] s ready step.off encoding matched)
    (gb10_hintCall_noSee x s ready step encoding matched)

theorem gb10SystemAliasBranchScope :
    SystemAliasBranchScope (fun s => MatchesChipFull gb10 s.regs) (fun s =>
      VheWitnessShape s ∧ vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧ NonSecureCycle s.regs) where
  bti := fun sites s ready off latch matched => gb10_takenBtiEdge_of_matches sites s ready off latch matched
  compatibleBranch := gb10_compatibleBranch_taken
  hintCall := gb10_hintCall_noSee
  msrImmediateBody := gb10_msrImmediateBody_noSee
  authBti := fun sites s ready off latch cfg => gb10_takenBtiEdge_of_matches sites s ready off latch cfg.1.hardware.full
  authenticate := fun s keyA mode ready off latch cfg =>
    gb10_pacProgram_noSee s keyA mode ready off latch cfg.1 cfg.2.1 cfg.2.2


end IsaWitness.Chip.GB10
end
