/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpSafeRaises
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.DecoderOutcomeCompose
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpEffectNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpSafeRaises
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.ScalarFpBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def FpOutcomeEdges (P : Regs → Prop) : Prop :=
  (∀ r v, P r → P {r with FPSR := v}) ∧
  (∀ (except : FPExc) (ctrl : BitVec 64) (s : State), ReadyBtiStep.ExecutionConfig s.regs →
    CycleExecReady s → P s.regs → DecoderOutcome (FPProcessException except ctrl) s)

variable {P : Regs → Prop}

theorem Effects.sail_outcome {α : Type} (m : Effects α) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (edges : FpOutcomeEdges P) (scope : P s.regs) (safe : SafeRaises m) :
    DecoderOutcome m.sail s := by
  induction m generalizing s with
  | pure v => exact cycleDecodeOutcome_of_ok rfl phase
  | alternate next ih =>
    have h := IsaWitness.Std.Forms.ScalarFP.Effects.alternateModel_run s cfg
    have outcome : (Effects.alternate next).sail s = (next (featureAt s.regs .FEAT_AFP)).sail s := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, h]
    exact decoderOutcome_of_eq outcome (ih _ s cfg phase scope (safe _))
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
    have exactRun : (Effects.query control next).sail s = (next plan.1).sail t := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
        control.model_run s cfg, plan, t]
    exact decoderOutcome_of_eq exactRun
      (ih plan.1 t (same.symm ▸ cfg) (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs same phase)
        (same.symm ▸ scope) (safe _))
  | ufc next ih =>
    let t := {s with regs := setUfc s.regs}
    have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
    have same : (Effects.ufc next).sail s = next.sail t := rfl
    exact decoderOutcome_of_eq same (ih t cfgT (cycleExecReady_fpsr s phase t.regs.FPSR)
      (edges.1 _ _ scope) safe)
  | tinyRound flag next ih =>
    cases flag
    · have same : (Effects.tinyRound false next).sail s = next.sail s := by
        simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
          tinyRoundModel_run false s cfg, Bool.false_eq_true, ↓reduceIte]
      exact decoderOutcome_of_eq same (ih s cfg phase scope safe)
    · let t := {s with regs := setUfc s.regs}
      have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
        ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
      have same : (Effects.tinyRound true next).sail s = next.sail t := by
        simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind,
          tinyRoundModel_run true s cfg, ↓reduceIte, t]
      exact decoderOutcome_of_eq same (ih t cfgT (cycleExecReady_fpsr s phase t.regs.FPSR)
        (edges.1 _ _ scope) safe)
  | bump site next ih =>
    let t := bumpState site s
    have same : (Effects.bump site next).sail s = next.sail t := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, occLabel_run, t]
    exact decoderOutcome_of_eq same
      (ih t cfg (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := s) (t := t) rfl phase) scope safe)
  | choose site generator h recorded next ih =>
    let t := bumpState site s
    obtain ⟨v, out⟩ := h (nextLabel site s) t
    change generator.run (nextLabel site s) (bumpState site s) = .ok v t at out
    have same : (Effects.choose site generator h recorded next).sail s = (next v).sail t := by
      simp only [IsaWitness.Std.Forms.ScalarFP.Effects.sail, Bind.bind, EStateM.bind, occLabel_run, out]
    exact decoderOutcome_of_eq same
      (ih v t cfg (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := s) (t := t) rfl phase)
        scope (safe v))
  | fpException except fpcr next ih =>
    change DecoderOutcome (EStateM.bind (FPProcessException except fpcr) fun _ => next.sail) s
    refine decoderOutcome_bind _ _ _ (edges.2 except fpcr s cfg phase scope) ?_
    intro v t h tPhase
    cases v
    have regs := fpProcessException_success_regs except fpcr s t cfg h
    exact ih t (processException_config except fpcr s t cfg h) tPhase
      (regs.symm ▸ edges.1 _ _ scope) safe
  | raise e =>
    change e = .Error_Undefined () at safe
    subst e
    exact cycleDecodeOutcome_of_undefined rfl phase

theorem Effects.lower_outcome {α : Type} (m : Effects α) (k : α → Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (edges : FpOutcomeEdges P) (scope : P s.regs) (safe : SafeRaises m)
    (rest : ∀ v t, m.sail s = .ok v t → CycleExecReady t → DecoderOutcome (k v).run t) :
    DecoderOutcome (m.lower k).run s :=
  decoderOutcome_of_eq (IsaWitness.Std.Forms.ScalarFP.Effects.lower_run m k s cfg)
    (decoderOutcome_bind m.sail (fun v => (k v).run) s (Effects.sail_outcome m s cfg phase edges scope safe) rest)


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
