/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.ProjStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Step.Shims

/-! Agreement for Sail actions with equal non-register state and an extensible register view. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 900000

@[expose] public section

@[expose] def SameNonRegs (s t : State) : Prop := { s with regs := t.regs } = t

theorem sameNonRegs_regs (s t : State) (r r' : Regs) (h : SameNonRegs s t) :
    SameNonRegs { s with regs := r } { t with regs := r' } := by
  change { s with regs := t.regs } = t at h
  have eq := @congrArg State State { s with regs := t.regs } t (fun u => { u with regs := r' }) h
  exact eq

theorem sameNonRegs_bump (site : Nat) (s t : State) (h : SameNonRegs s t) :
    SameNonRegs (bumpState site s) (bumpState site t) ∧ nextLabel site s = nextLabel site t := by
  change { s with regs := t.regs } = t at h
  have labels := @congrArg State ChoiceLabel { s with regs := t.regs } t (nextLabel site) h
  exact ⟨congrArg (bumpState site) h, labels⟩

theorem sameNonRegs_skip (ks : List Nat) (s t : State) (h : SameNonRegs s t) :
    SameNonRegs (skipState ks s) (skipState ks t) := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ih _ _ (sameNonRegs_bump k s t h).1

private theorem logEvent_congr {V : List Loc} (event : Sail.ConcurrencyInterfaceV1.Event)
    (s t : State)
    (h : Agree V s.regs t.regs) (hm : SameNonRegs s t) :
    ResRel V SameNonRegs (PreSail.logEvent event s) (PreSail.logEvent event t) := by
  refine ⟨rfl, h, ?_⟩
  change { s with regs := t.regs } = t at hm
  have eq := @congrArg State State { s with regs := t.regs } t
    (fun u => { u with events := u.events.push event }) hm
  exact eq

@[expose] def ActionAgreement {α : Type} (V : List Loc) (M : State → State → Prop)
    (action : SailM α) : Prop :=
  ∀ s t, Agree V s.regs t.regs → M s t → ResRel V M (action s) (action t)

theorem ActionAgreement.pure {α : Type} {V : List Loc} {M : State → State → Prop} (a : α) :
    ActionAgreement V M (pure a) :=
  fun _ _ agree hm => ⟨rfl, agree, hm⟩

theorem ActionAgreement.throw {α : Type} {V : List Loc} {M : State → State → Prop}
    (e : Sail.Error exception) : ActionAgreement (α := α) V M (throw e) :=
  fun _ _ agree hm => ⟨rfl, agree, hm⟩

theorem ActionAgreement.bind {α β : Type} {V : List Loc} {M : State → State → Prop}
    {first : SailM α} {next : α → SailM β}
    (hfirst : ActionAgreement V M first) (hnext : ∀ a, ActionAgreement V M (next a)) :
    ActionAgreement V M (first >>= next) := by
  intro s t agree hm
  have h := hfirst s t agree hm
  cases hs : first s with
  | ok a u =>
    cases ht : first t with
    | error err v => simp only [hs, ht, ResRel] at h
    | ok b v =>
      simp only [hs, ht, ResRel] at h
      obtain ⟨rfl, same, related⟩ := h
      simpa only [Bind.bind, EStateM.bind, hs, ht] using hnext _ _ _ same related
  | error err u =>
    cases ht : first t with
    | ok b v => simp only [hs, ht, ResRel] at h
    | error err' v =>
      simpa only [Bind.bind, EStateM.bind, hs, ht, ResRel] using h

private theorem writeByte_agreement {V : List Loc} (addr : Nat) (byte : BitVec 8) :
    ActionAgreement V SameNonRegs (PreSail.writeByte addr byte : SailM PUnit) := by
  intro s t ha hm
  exact ⟨rfl, ha, @congrArg State State { s with regs := t.regs } t
    (fun u => { u with mem := u.mem.insert addr byte }) hm⟩

private theorem ActionAgreement.tryCatch {α : Type} {V : List Loc} {p : SailM α}
    {handle : Sail.Error exception → SailM α}
    (h : ActionAgreement V SameNonRegs p) (k : ∀ e, ActionAgreement V SameNonRegs (handle e)) :
    ActionAgreement V SameNonRegs (EStateM.tryCatch p handle) := by
  intro s t ha hm
  have hp := h s t ha hm
  cases hs : p s with
  | ok v u =>
    cases ht : p t with
    | error err w => simp only [hs, ht, ResRel] at hp
    | ok v' w => simpa only [EStateM.tryCatch, hs, ht] using hp
  | error err u =>
    cases ht : p t with
    | ok v w => simp only [hs, ht, ResRel] at hp
    | error err' w =>
      simp only [hs, ht, ResRel] at hp
      obtain ⟨rfl, a, m⟩ := hp
      simp only [EStateM.tryCatch, hs, ht]
      change ResRel V SameNonRegs (handle err u) (handle err w)
      exact k err u w a m

theorem agreeClosed (V : List Loc) :
    ClosedRL (Agree V) (fun {α : Type} (p : SailM α) => ActionAgreement V SameNonRegs p) where
  pure := ActionAgreement.pure
  bind := fun _ _ => ActionAgreement.bind
  throw := ActionAgreement.throw
  readReg := fun r eq s t h m => ⟨eq s.regs t.regs h, h, m⟩
  logEvent := fun e s t => logEvent_congr e s t
  occLabel := fun n s t ha hm => by
    have h := sameNonRegs_bump n s t hm
    exact ⟨h.2, ha, h.1⟩
  chooseAt := fun q label s t ha hm => by
    have h : s.choiceState = t.choiceState :=
      @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
    exact ⟨congrArg (oracleChoiceSource.chooseAt q label) h, ha, hm⟩
  choose := fun q s t ha hm => by
    have e : s.choiceState = t.choiceState :=
      @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
    refine ⟨congrArg (oracleChoiceSource.choose q) e, ha, ?_⟩
    exact @congrArg State State { s with regs := t.regs } t
      (fun u => { u with choiceState := oracleChoiceSource.nextState q u.choiceState }) hm
  writeByte := writeByte_agreement
  tryCatch := fun _ _ => ActionAgreement.tryCatch

@[expose, irreducible] def ActionRequires {α : Type} (reads : List Loc) (p : SailM α) : Prop :=
  ∀ V, (∀ l ∈ reads, l ∈ V) → ActionAgreement V SameNonRegs p

theorem actionRequires_run {α : Type} {reads V : List Loc} {p : SailM α}
    (h : ActionRequires reads p) (mem : ∀ l ∈ reads, l ∈ V) : ActionAgreement V SameNonRegs p :=
  (show ∀ V, (∀ l ∈ reads, l ∈ V) → ActionAgreement V SameNonRegs p by
    simpa only [ActionRequires] using h) V mem

theorem actionRequires_closed (reads : List Loc) : ClosedRL (Agree reads)
    (fun {α : Type} (p : SailM α) => ActionRequires reads p) where
  pure := by
    intro α a
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).pure a
  bind := by
    intro α β first next h₁ h₂
    unfold ActionRequires
    intro V mem
    exact (agreeClosed V).bind first next (actionRequires_run h₁ mem)
      (fun a => actionRequires_run (h₂ a) mem)
  throw := by
    intro α error
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).throw error
  readReg := by
    intro α reg eq
    unfold ActionRequires
    intro V mem
    exact (agreeClosed V).readReg reg (fun a b all => eq a b (agree_mono' mem all))
  logEvent := by
    intro event
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).logEvent event
  occLabel := by
    intro site
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).occLabel site
  chooseAt := by
    intro q label
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).chooseAt q label
  choose := by
    intro q
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).choose q
  writeByte := by
    intro address value
    unfold ActionRequires
    intro V _
    exact (agreeClosed V).writeByte address value
  tryCatch := by
    intro α p handle hp hh
    unfold ActionRequires
    intro V mem
    exact (agreeClosed V).tryCatch p handle (actionRequires_run hp mem)
      (fun err => actionRequires_run (hh err) mem)

end

end IsaWitness.Std.UserView
