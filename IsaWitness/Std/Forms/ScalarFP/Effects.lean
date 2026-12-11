/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Effects.Defs
import all IsaWitness.Std.Forms.ScalarFP.Effects.Defs
public import IsaWitness.Std.Forms.ScalarFP.Exception

public section

/-! Typed intermediate results for scalar FP programs, lowered to the ordinary effect language. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

namespace ControlQuery

@[expose] def lower : ControlQuery → (Bool → Prog) → Prog
  | .aarch32, next => next false
  | .streaming, next => .peek SimdAccess.streaming next
  | .fullA64, next => askFullA64 next

theorem model_run (query : ControlQuery) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    query.model s = .ok (query.plan s.regs).1 (BtiStep.bumpsState (query.plan s.regs).2 s) := by
  cases query with
  | aarch32 => exact usingAArch32_run s cfg.aarch64 cfg.aa64el0
  | fullA64 => exact fullA64Model_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  | streaming =>
    cases h : featureAt s.regs .FEAT_SME <;>
      simp only [model, plan, InStreamingMode, HaveSME, feature_run, h, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, pstate_get, SimdAccess.streaming, Bool.false_eq_true,
        Bool.true_eq, Bool.false_and, Bool.true_and, ↓reduceIte] <;> rfl

theorem lower_run (query : ControlQuery) (k : Bool → Prog) (s : State) :
    (query.lower k).run s =
      (k (query.plan s.regs).1).run (BtiStep.bumpsState (query.plan s.regs).2 s) := by
  cases query with
  | aarch32 => rfl
  | streaming => exact Prog.run_peek _ _ _
  | fullA64 => exact askFullA64_run k s

end ControlQuery

theorem setUfc_frames : Footprint.Frames [.field .FPSR] setUfc := by
  intro r
  rfl

private theorem tinyRoundModel_run (fpexc : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    tinyRoundModel fpexc s = .ok () (if fpexc then { s with regs := setUfc s.regs } else s) := by
  cases fpexc <;>
    simp only [tinyRoundModel, Bind.bind, EStateM.bind, usingAArch32_run s cfg.aarch64 cfg.aa64el0,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> rfl

namespace Effects

@[expose] def lower {α : Type} (m : Effects α) (k : α → Prog) : Prog :=
  match m with
  | .pure a => k a
  | .alternate next => .peek (fun r => featureAt r .FEAT_AFP) (fun a => lower (next a) k)
  | .query control next => control.lower (fun a => lower (next a) k)
  | .ufc next => .setRegs (fun _ => setUfc) [.field .FPSR] (fun _ => setUfc_frames) (lower next k)
  | .tinyRound fpexc next =>
    if fpexc then .setRegs (fun _ => setUfc) [.field .FPSR] (fun _ => setUfc_frames) (lower next k)
    else lower next k
  | .bump site next => .bump site (lower next k)
  | .choose site generator _ _ next => .choose site generator (fun a => lower (next a) k)
  | .fpException except fpcr next => processException except fpcr (lower next k)
  | .raise e => .raise (fun _ => e)

theorem lower_reads {α : Type} (m : Effects α) (k : α → Prog) {ls : List Loc}
    (access : ∀ l ∈ accessReads, l ∈ ls) (fpsr : Loc.field .FPSR ∈ ls)
    (tail : ∀ a, (k a).Reads ls) : (m.lower k).Reads ls := by
  have sticky {p : Prog} (hp : p.Reads ls) :
      (Prog.setRegs (fun _ => setUfc) [.field .FPSR] (fun _ => setUfc_frames) p).Reads ls := by
    refine .setRegs (fun _ _ r r' _ agree => ?_) hp
    have same : r.FPSR = r'.FPSR := by
      have output := congrArg (fun regs : Regs => regs.FPSR) (agree _ fpsr)
      exact output
    intro l membership
    simp only [List.mem_singleton] at membership
    subst l
    simp only [Loc.copy, setUfc, same]
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    exact .peek (fun _ _ h => FeatureGate.feature_agree .FEAT_AFP h
      (access _ (by decide : Loc.field .FeatureImpl ∈ accessReads))) ih
  | query control next ih =>
    cases control
    · exact ih false
    · exact .peek (by simd_reads access) ih
    · exact askFullA64_reads access ih
  | ufc next ih => exact sticky ih
  | tinyRound fpexc next ih => cases fpexc; exact ih; exact sticky ih
  | bump site next ih => exact .bump ih
  | choose site generator h recorded next ih => exact .choose ih
  | fpException except fpcr next ih => exact processException_reads access fpsr except fpcr ih
  | raise e => exact .raise (fun _ _ _ => rfl)


theorem lower_effects {α : Type} (m : Effects α) (k : α → Prog)
    {ws : List Loc} {cs : List CallKind} {ks : List Nat}
    (fpsr : Loc.field .FPSR ∈ ws) (takeKind : CallKind.takeException ∈ cs)
    (unknown : 6 ∈ ks) (space : 137 ∈ ks) (record : 721 ∈ ks)
    (arithmetic : ∀ l ∈ arithmeticChoiceSites, l ∈ ks)
    (tail : ∀ a, ProgramEffects ws cs ks (k a)) : ProgramEffects ws cs ks (m.lower k) := by
  have singleton : ∀ l ∈ [.field .FPSR], l ∈ ws := by
    intro l hl
    exact (List.mem_singleton.mp hl).symm ▸ fpsr
  induction m with
  | pure a => exact tail a
  | alternate next ih => exact .peek ih
  | query control next ih =>
    cases control
    · exact ih false
    · exact .peek ih
    · exact ProgramEffects.askFullA64 ih
  | ufc next ih => exact .setRegs singleton ih
  | tinyRound fpexc next ih => cases fpexc; exact ih; exact .setRegs singleton ih
  | bump site next ih => exact .bump ih
  | choose site generator h recorded next ih => exact .choose (arithmetic _ recorded) ih
  | fpException except fpcr next ih => exact processException_effects fpsr takeKind unknown space record _ _ ih
  | raise e => exact .raise _

theorem alternateModel_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    alternateModel s = .ok (featureAt s.regs .FEAT_AFP) s := by
  cases hf : featureAt s.regs .FEAT_AFP <;>
    simp [alternateModel, HaveAltFP, feature_run, hf, Bind.bind, EStateM.bind,
      usingAArch32_run s cfg.aarch64 cfg.aa64el0] <;> rfl

theorem sail_bind {α β : Type} (m : Effects α) (k : α → Effects β) :
    sail (bind m k) = EStateM.bind (sail m) (fun a => sail (k a)) := by
  funext s
  induction m generalizing s with
  | pure a => rfl
  | alternate next ih =>
    cases e : alternateModel s with
    | error failure t => simp only [bind, sail, Bind.bind, EStateM.bind, e]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, e] using ih a t
  | query control next ih =>
    cases h : control.model s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih a t
  | ufc next ih =>
    cases h : ufcModel s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih t
  | tinyRound fpexc next ih =>
    cases h : tinyRoundModel fpexc s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, h]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, h] using ih t
  | bump site next ih =>
    simpa only [bind, sail, Bind.bind, EStateM.bind, occLabel_run] using ih (bumpState site s)
  | choose site generator h recorded next ih =>
    obtain ⟨a, ha⟩ := h (nextLabel site s) (bumpState site s)
    simpa only [bind, sail, Bind.bind, EStateM.bind, occLabel_run, ha] using ih a (bumpState site s)
  | fpException except fpcr next ih =>
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [bind, sail, Bind.bind, EStateM.bind, hx]
    | ok a t => simpa only [bind, sail, Bind.bind, EStateM.bind, hx] using ih t
  | raise e => rfl

theorem lower_run {α : Type} (m : Effects α) (k : α → Prog) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (lower m k).run s = EStateM.bind (sail m) (fun a => (k a).run) s := by
  induction m generalizing s with
  | pure a => rfl
  | alternate next ih =>
    simpa only [lower, Prog.run_peek, sail, Bind.bind, EStateM.bind, alternateModel_run s ready] using
      ih (featureAt s.regs .FEAT_AFP) s ready
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have tCfg : ReadyBtiStep.ExecutionConfig t.regs := by
      show ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState plan.2 s).regs
      rwa [BtiStep.bumpsState_regs]
    simpa only [lower, ControlQuery.lower_run, sail, Bind.bind, EStateM.bind, control.model_run s ready] using
      ih plan.1 t tCfg
  | ufc next ih =>
    let t := { s with regs := setUfc s.regs }
    have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    have h : ufcModel s = .ok () t := rfl
    simpa only [lower, Prog.run_setRegs, sail, Bind.bind, EStateM.bind, h] using ih t cfg
  | tinyRound fpexc next ih =>
    let t := { s with regs := setUfc s.regs }
    have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    cases fpexc
    · simpa only [lower, sail, Bind.bind, EStateM.bind, tinyRoundModel_run false s ready,
        Bool.false_eq_true, ↓reduceIte] using ih s ready
    · simpa only [lower, sail, Bind.bind, EStateM.bind, tinyRoundModel_run true s ready,
        Bool.true_eq, ↓reduceIte, Prog.run_setRegs] using ih t cfg
  | bump site next ih =>
    simpa only [lower, Prog.run_bump, sail, Bind.bind, EStateM.bind, occLabel_run] using
      ih (bumpState site s) ready
  | choose site generator h recorded next ih =>
    obtain ⟨a, ha⟩ := h (nextLabel site s) (bumpState site s)
    simpa only [lower, Prog.run_choose, sail, Bind.bind, EStateM.bind, occLabel_run, ha] using
      ih a (bumpState site s) ready
  | fpException except fpcr next ih =>
    rw [lower, ← processException_run except fpcr s ready]
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [sail, Bind.bind, EStateM.bind, hx]
    | ok a t =>
      have tReady := processException_config except fpcr s t ready hx
      simpa only [sail, Bind.bind, EStateM.bind, hx] using ih t tReady
  | raise e => rfl

theorem ready_of_sail_ok {α : Type} (m : Effects α) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) (value : α) (out : State)
    (success : m.sail s = .ok value out) : ReadyBtiStep.ExecutionConfig out.regs := by
  induction m generalizing s with
  | pure a =>
    change EStateM.Result.ok a s = .ok value out at success
    cases success
    exact ready
  | alternate next ih =>
    simp only [sail, Bind.bind, EStateM.bind, alternateModel_run s ready] at success
    exact ih _ s ready success
  | query control next ih =>
    let plan := control.plan s.regs
    let t := BtiStep.bumpsState plan.2 s
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by
      show ReadyBtiStep.ExecutionConfig (BtiStep.bumpsState plan.2 s).regs
      rwa [BtiStep.bumpsState_regs]
    simp only [sail, Bind.bind, EStateM.bind, control.model_run s ready] at success
    exact ih plan.1 t tReady success
  | ufc next ih =>
    let t := { s with regs := setUfc s.regs }
    have tReady : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    have effect : ufcModel s = .ok () t := rfl
    simp only [sail, Bind.bind, EStateM.bind, effect] at success
    exact ih _ tReady success
  | tinyRound fpexc next ih =>
    let t := { s with regs := setUfc s.regs }
    have tReady : ReadyBtiStep.ExecutionConfig t.regs :=
      ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
    cases fpexc
    · simp only [sail, Bind.bind, EStateM.bind, tinyRoundModel_run false s ready, Bool.false_eq_true,
        ↓reduceIte] at success
      exact ih s ready success
    · simp only [sail, Bind.bind, EStateM.bind, tinyRoundModel_run true s ready, Bool.true_eq,
        ↓reduceIte] at success
      exact ih t tReady success
  | bump site next ih =>
    simp only [sail, Bind.bind, EStateM.bind, occLabel_run] at success
    exact ih (bumpState site s) ready success
  | choose site generator h recorded next ih =>
    obtain ⟨a, ha⟩ := h (nextLabel site s) (bumpState site s)
    simp only [sail, Bind.bind, EStateM.bind, occLabel_run, ha] at success
    exact ih a (bumpState site s) ready success
  | fpException except fpcr next ih =>
    cases hx : FPProcessException except fpcr s with
    | error e t => simp only [sail, Bind.bind, EStateM.bind, hx, reduceCtorEq] at success
    | ok a t =>
      simp only [sail, Bind.bind, EStateM.bind, hx] at success
      exact ih t (processException_config except fpcr s t ready hx) success
  | raise e => cases success

@[simp] theorem sail_pure {α : Type} (x : α) : sail (.pure x : Effects α) = (Pure.pure x : SailM α) := rfl

theorem sail_bind_effect {α β : Type} (m : Effects α) (k : α → Effects β) :
    sail (m >>= k) = (sail m >>= fun a => sail (k a)) :=
  sail_bind m k

theorem sail_map_effect {α β : Type} (f : α → β) (m : Effects α) :
    sail (f <$> m) = (f <$> sail m) := by
  rw [show f <$> m = (m >>= fun a => Effects.pure (f a)) from rfl, sail_bind_effect]
  funext s
  simp only [Functor.map, EStateM.map]
  cases h : sail m s <;> simp only [Bind.bind, EStateM.bind, sail, h] <;> rfl

theorem sail_if {α : Type} (p : Prop) [Decidable p] (yes no : Effects α) :
    sail (if p then yes else no) = if p then sail yes else sail no := by
  split <;> rfl

@[simp] theorem sail_alternateFP : sail alternateFP = alternateModel := by
  funext s
  cases h : alternateModel s <;> simp only [alternateFP, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_signal (except : FPExc) (fpcr : BitVec 64) :
    sail (signal except fpcr) = FPProcessException except fpcr := by
  funext s
  cases h : FPProcessException except fpcr s with
  | ok a t => cases a; simp only [signal, sail, Bind.bind, EStateM.bind, h]; rfl
  | error e t => simp only [signal, sail, Bind.bind, EStateM.bind, h]

@[simp] theorem sail_ask (control : ControlQuery) : sail (ask control) = control.model := by
  funext s
  cases h : control.model s <;> simp only [ask, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_markUnderflow : sail markUnderflow = ufcModel := by
  funext s
  rfl

@[simp] theorem sail_markTinyRound (fpexc : Bool) : sail (markTinyRound fpexc) = tinyRoundModel fpexc := by
  funext s
  cases h : tinyRoundModel fpexc s with
  | error e t => simp only [markTinyRound, sail, Bind.bind, EStateM.bind, h]
  | ok a t => cases a; simp only [markTinyRound, sail, Bind.bind, EStateM.bind, h] <;> rfl

@[simp] theorem sail_sample {α : Type} (site : Nat) (generator : Undef α) (pureDraw : generator.Pure)
    (recorded : site ∈ arithmeticChoiceSites) :
    sail (sample site generator pureDraw recorded) = (do let label ← occLabel site; generator.run label) := by
  funext s
  obtain ⟨v, hv⟩ := pureDraw (nextLabel site s) (bumpState site s)
  simp only [sample, sail, Bind.bind, EStateM.bind, occLabel_run, hv] <;> rfl


end Effects
end IsaWitness.Std.Forms.ScalarFP
