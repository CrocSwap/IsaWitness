/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
import IsaWitness.ModelIface.Step.Leak.Internal.Leak
import ArmFull

/-! Paired successful execution, event deltas, and state invariants. -/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 300000

/-- Agreement on the pre-translation public registers and oracle. -/
structure WalkPair (s t : State) : Prop where
  regs : UserContentRegsEq s.regs t.regs
  oracle : s.choiceState = t.choiceState
  occurrences : s.choiceOcc = t.choiceOcc

def ReadsAgree (s t : State) (events : List Event) : Prop :=
  ∀ pa ∈ events.flatMap readBytes, memOf s pa = memOf t pa

def PreservesMemoryAgreement (s t u v : State) : Prop :=
  ∀ pa, memOf s pa = memOf t pa → memOf u pa = memOf v pa

def AppendsEvents (s t : State) (events : List Event) : Prop :=
  t.events.toList = s.events.toList ++ events

theorem AppendsEvents.trans {s t u : State} {a b : List Event}
    (first : AppendsEvents s t a) (second : AppendsEvents t u b) :
    AppendsEvents s u (a ++ b) := by
  unfold AppendsEvents at *
  rw [second, first, List.append_assoc]

theorem eventDelta_of_appends {s t : State} {events : List Event}
    (h : AppendsEvents s t events) : eventDelta s t = events := by
  have len : s.events.toList.length = s.events.size := Array.length_toList
  simp only [eventDelta, Array.toList_extract]
  rw [show t.events.size = t.events.toList.length from Array.length_toList.symm]
  rw [show t.events.toList = s.events.toList ++ events from h]
  rw [List.extract, ← len, List.drop_left, List.length_append, Nat.add_sub_cancel_left,
      List.take_length]

structure WalkPairAfter (s t u v : State) : Prop where
  pair : WalkPair u v
  memory : PreservesMemoryAgreement s t u v

def PairedSuccess {α : Type} (walk : SailM α) : Prop :=
  ∀ {s t u v : State} {a b : α} {left right : List Event},
    WalkPair s t → walk s = .ok a u → walk t = .ok b v →
    AppendsEvents s u left → AppendsEvents t v right → ReadsAgree s t left →
    a = b ∧ left.map eraseValue = right.map eraseValue ∧ WalkPairAfter s t u v

/-- Append-only execution gives the compositional event witnesses. -/
def SuccessAppends {α : Type} (walk : SailM α) : Prop :=
  ∀ {s t : State} {v : α}, walk s = .ok v t → ∃ events, AppendsEvents s t events

theorem bind_success {α β : Type} (x : SailM α) (f : α → SailM β)
    {s t : State} {v : β} (h : (x >>= f) s = .ok v t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok v t := by
  simp only [Bind.bind, EStateM.bind] at h
  cases run : x s with
  | error e u => rw [run] at h; cases h
  | ok a u => rw [run] at h; exact ⟨a, u, rfl, h⟩

theorem PairedSuccess.bind {α β : Type} {x : SailM α} {f : α → SailM β}
    (hx : PairedSuccess x) (hf : ∀ a, PairedSuccess (f a))
    (ex : SuccessAppends x) (ef : ∀ a, SuccessAppends (f a)) :
    PairedSuccess (x >>= f) := by
  intro s t u v a b left right views runLeft runRight leftAppend rightAppend read
  obtain ⟨c, s', sFirst, sSecond⟩ := bind_success x f runLeft
  obtain ⟨d, t', tFirst, tSecond⟩ := bind_success x f runRight
  obtain ⟨l₁, e₁⟩ := ex sFirst
  obtain ⟨r₁, e₂⟩ := ex tFirst
  obtain ⟨l₂, e₃⟩ := ef c sSecond
  obtain ⟨r₂, e₄⟩ := ef d tSecond
  have hLeft := (eventDelta_of_appends leftAppend).symm.trans (eventDelta_of_appends (e₁.trans e₃))
  have hRight := (eventDelta_of_appends rightAppend).symm.trans
      (eventDelta_of_appends (e₂.trans e₄))
  subst left right
  have readsFirst : ReadsAgree s t l₁ := fun pa h =>
    read pa (by rw [List.flatMap_append]; exact List.mem_append_left _ h)
  obtain ⟨rfl, sameFirst, afterFirst⟩ := hx views sFirst tFirst e₁ e₂ readsFirst
  have readsSecond : ReadsAgree s' t' l₂ := fun pa h =>
    afterFirst.memory pa (read pa (by rw [List.flatMap_append]; exact List.mem_append_right _ h))
  obtain ⟨result, sameSecond, afterSecond⟩ := hf _ afterFirst.pair sSecond tSecond e₃ e₄ readsSecond
  refine ⟨result, ?_, afterSecond.pair, fun pa h => afterSecond.memory pa (afterFirst.memory pa h)⟩
  simp only [List.map_append, sameFirst, sameSecond]

end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxHeartbeats 300000

private theorem noEventsAppends {s t : State} (same : t.events = s.events) :
    AppendsEvents s t [] := by
  rw [AppendsEvents, same, List.append_nil]

/-- Lift a state-passing equation for a computation that appends no events. -/
theorem noEventPair {α : Type} {action : SailM α} {answer : State → α} {after : State → State}
    (step : ∀ s, action s = .ok (answer s) (after s))
    (events : ∀ s, (after s).events = s.events)
    (agree : ∀ s t, WalkPair s t → answer s = answer t ∧ WalkPairAfter s t (after s) (after t)) :
    SuccessAppends action ∧ PairedSuccess action := by
  constructor
  · intro s t v h
    rw [step] at h
    cases h
    exact ⟨[], noEventsAppends (events s)⟩
  · intro s t u v a b left right views ranLeft ranRight leftAppend rightAppend _
    rw [step] at ranLeft ranRight
    cases ranLeft
    cases ranRight
    have l := (eventDelta_of_appends leftAppend).symm.trans
      (eventDelta_of_appends (noEventsAppends (events s)))
    have r := (eventDelta_of_appends rightAppend).symm.trans
      (eventDelta_of_appends (noEventsAppends (events t)))
    subst left right
    obtain ⟨result, frame⟩ := agree s t views
    exact ⟨result, rfl, frame⟩

theorem pairedPure {α : Type} (value : α) :
    SuccessAppends (pure value : SailM α) ∧ PairedSuccess (pure value : SailM α) :=
  noEventPair (answer := fun _ => value) (after := id) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => ⟨rfl, h, fun _ same => same⟩)

theorem pairedChooseAt (p : Sail.Primitive) (label : ChoiceLabel) :
    SuccessAppends (PreSail.chooseAt p label : SailM _) ∧
      PairedSuccess (PreSail.chooseAt p label : SailM _) :=
  noEventPair (answer := fun s => oracleChoiceSource.chooseAt p label s.choiceState)
    (after := id) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => ⟨congrArg _ h.oracle, h, fun _ same => same⟩)

private def afterOcc (site : Nat) (s : State) : State :=
  { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }

theorem pairedOccLabel (site : Nat) :
    SuccessAppends (PreSail.occLabel site : SailM _) ∧
      PairedSuccess (PreSail.occLabel site : SailM _) :=
  noEventPair (answer := fun s => .occ site (s.choiceOcc.getD site 0))
    (after := afterOcc site) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => ⟨congrArg (fun m => ChoiceLabel.occ site (m.getD site 0)) h.occurrences,
      ⟨h.regs, h.oracle, congrArg (fun m => m.insert site (m.getD site 0 + 1)) h.occurrences⟩,
      fun _ same => same⟩)
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 350000

public def Checked {α : Type} (action : SailM α) :=
  SuccessAppends action ∧ PairedSuccess action

theorem checkedBind {α β : Type} {first : SailM α} {next : α → SailM β}
    (h : Checked first) (k : ∀ a, Checked (next a)) : Checked (first >>= next) := by
  refine ⟨?_, PairedSuccess.bind h.2 (fun a => (k a).2) h.1 (fun a => (k a).1)⟩
  intro s t v ran
  obtain ⟨a, mid, r₁, r₂⟩ := bind_success first next ran
  obtain ⟨e₁, h₁⟩ := h.1 r₁
  obtain ⟨e₂, h₂⟩ := (k a).1 r₂
  exact ⟨e₁ ++ e₂, h₁.trans h₂⟩

theorem checkedThrow {α : Type} (e : Sail.Error exception) : Checked (throw e : SailM α) := by
  constructor
  · intro s t v h
    cases h
  · intro s t u v a b left right hp h
    cases h

abbrev CheckedE {ε α : Type} (action : SailME ε α) :=
  Checked (ExceptT.run action)

theorem checkedBindE {ε α β : Type} {first : SailME ε α} {next : α → SailME ε β}
    (h : CheckedE first) (k : ∀ a, CheckedE (next a)) : CheckedE (first >>= next) := by
  have eq : ExceptT.run (first >>= next) =
      (ExceptT.run first >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        match result with
        | .ok a => ExceptT.run (next a)
        | .error e => pure (.error e)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1
    funext result
    cases result <;> rfl
  unfold CheckedE
  rw [eq]
  refine checkedBind h ?_
  intro result
  cases result with
  | ok a => exact k a
  | error e => exact pairedPure (Except.error e)

theorem checkedRunE {α : Type} {m : SailME α α} (h : CheckedE m) : Checked (SailME.run m) := by
  unfold SailME.run PreSail.PreSailME.run
  refine checkedBind h ?_
  intro result
  cases result with
  | ok a => exact pairedPure a
  | error e =>
    cases e with
    | inl e => exact checkedThrow e
    | inr a => exact pairedPure a

theorem checkedLiftE {ε α : Type} {m : SailM α} (h : Checked m) :
    CheckedE (liftM m : SailME ε α) := by
  change Checked (Except.ok <$> m : SailM (Except (Sail.Error exception ⊕ ε) α))
  have eq : (Except.ok <$> m : SailM (Except (Sail.Error exception ⊕ ε) α)) =
      (m >>= fun a => pure (.ok a)) := by
    funext s
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind]
    cases m s <;> rfl
  rw [eq]
  exact checkedBind h (fun a => pairedPure (Except.ok a))

theorem checkedUntilE {ε α : Type} (fuel : Nat) (cond : α → SailME ε Bool) (step : α → SailME ε α)
    (hc : ∀ a, CheckedE (cond a)) (hs : ∀ a, CheckedE (step a)) (init : α) :
    CheckedE (sailUntilFuelM fuel cond init step) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    exact checkedLiftE (checkedThrow _)
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine checkedBindE (hs init) fun state => checkedBindE (hc state) fun check => ?_
    cases check
    · exact ih state
    · exact pairedPure (Except.ok state)
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem checkedBindWhen {α β : Type} {first : SailM α} {next : α → SailM β} {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, first s = .ok a t → reachable a)
    (h : Checked first) (k : ∀ a, reachable a → Checked (next a)) :
    Checked (first >>= next) := by
  constructor
  · intro s t b ran
    obtain ⟨a, mid, r₁, r₂⟩ := bind_success first next ran
    obtain ⟨e₁, h₁⟩ := h.1 r₁
    obtain ⟨e₂, h₂⟩ := (k a (project r₁)).1 r₂
    exact ⟨e₁ ++ e₂, h₁.trans h₂⟩
  · intro s t u v a b left right views runLeft runRight leftAppend rightAppend read
    obtain ⟨c, s', sFirst, sSecond⟩ := bind_success first next runLeft
    obtain ⟨d, t', tFirst, tSecond⟩ := bind_success first next runRight
    obtain ⟨l₁, e₁⟩ := h.1 sFirst
    obtain ⟨r₁, e₂⟩ := h.1 tFirst
    obtain ⟨l₂, e₃⟩ := (k c (project sFirst)).1 sSecond
    obtain ⟨r₂, e₄⟩ := (k d (project tFirst)).1 tSecond
    have leftEq := (eventDelta_of_appends leftAppend).symm.trans
        (eventDelta_of_appends (e₁.trans e₃))
    have rightEq := (eventDelta_of_appends rightAppend).symm.trans
        (eventDelta_of_appends (e₂.trans e₄))
    subst left right
    have readsFirst : ReadsAgree s t l₁ := fun pa hit =>
      read pa (by rw [List.flatMap_append]; exact List.mem_append_left _ hit)
    obtain ⟨rfl, sameFirst, afterFirst⟩ := h.2 views sFirst tFirst e₁ e₂ readsFirst
    have readsSecond : ReadsAgree s' t' l₂ := fun pa hit =>
      afterFirst.memory pa (read pa (by rw [List.flatMap_append]; exact List.mem_append_right _
                                     hit))
    obtain ⟨result, sameSecond, afterSecond⟩ :=
      (k c (project sFirst)).2 afterFirst.pair sSecond tSecond e₃ e₄ readsSecond
    refine ⟨result, ?_, afterSecond.pair,
            fun pa hit => afterSecond.memory pa (afterFirst.memory pa hit)⟩
    simp only [List.map_append, sameFirst, sameSecond]
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 350000

/-- The success relation restricted to states satisfying a walk invariant. -/
def PairedSuccessOn {α : Type} (scope : State → Prop) (walk : SailM α) : Prop :=
  ∀ {s t u v : State} {a b : α} {left right : List Event}, scope s → scope t →
    WalkPair s t → walk s = .ok a u → walk t = .ok b v →
    AppendsEvents s u left → AppendsEvents t v right → ReadsAgree s t left →
    a = b ∧ left.map eraseValue = right.map eraseValue ∧ WalkPairAfter s t u v

def ScopedChecked {α : Type} (scope : State → Prop) (action : SailM α) : Prop :=
  (∀ {s t : State} {v : α}, scope s → action s = .ok v t → ∃ events, AppendsEvents s t events) ∧
    PairedSuccessOn scope action

theorem checkedToScoped {α : Type} {scope : State → Prop} {walk : SailM α}
    (h : Checked walk) : ScopedChecked scope walk :=
  ⟨fun _ => h.1, fun _ _ => h.2⟩

/-- Value invariants and preserved input controls are sufficient at a successful bind. -/
theorem scopedBindWhen {α β : Type} {scope : State → Prop} {first : SailM α} {next : α → SailM β}
    {reachable : α → Prop}
    (project : ∀ {s t : State} {a : α}, scope s → first s = .ok a t → reachable a ∧ scope t)
    (h : ScopedChecked scope first) (k : ∀ a, reachable a → ScopedChecked scope (next a))
    :
    ScopedChecked scope (first >>= next) := by
  constructor
  · intro s t b scopeStart ran
    obtain ⟨a, mid, r₁, r₂⟩ := bind_success first next ran
    obtain ⟨reach, scopeMid⟩ := project scopeStart r₁
    obtain ⟨e₁, h₁⟩ := h.1 scopeStart r₁
    obtain ⟨e₂, h₂⟩ := (k a reach).1 scopeMid r₂
    exact ⟨e₁ ++ e₂, h₁.trans h₂⟩
  · intro s t u v a b left right scS scT views runLeft runRight leftAppend rightAppend read
    obtain ⟨c, s', sFirst, sSecond⟩ := bind_success first next runLeft
    obtain ⟨d, t', tFirst, tSecond⟩ := bind_success first next runRight
    obtain ⟨l₁, e₁⟩ := h.1 scS sFirst
    obtain ⟨r₁, e₂⟩ := h.1 scT tFirst
    obtain ⟨canReach, scS'⟩ := project scS sFirst
    obtain ⟨canReachRight, scT'⟩ := project scT tFirst
    obtain ⟨l₂, e₃⟩ := (k c canReach).1 scS' sSecond
    obtain ⟨r₂, e₄⟩ := (k d canReachRight).1 scT' tSecond
    have leftEq := (eventDelta_of_appends leftAppend).symm.trans
        (eventDelta_of_appends (e₁.trans e₃))
    have rightEq := (eventDelta_of_appends rightAppend).symm.trans
        (eventDelta_of_appends (e₂.trans e₄))
    subst left right
    have readsFirst : ReadsAgree s t l₁ := fun pa hit =>
      read pa (by rw [List.flatMap_append]; exact List.mem_append_left _ hit)
    obtain ⟨rfl, sameFirst, afterFirst⟩ := h.2 scS scT views sFirst tFirst e₁ e₂ readsFirst
    have readsSecond : ReadsAgree s' t' l₂ := fun pa hit =>
      afterFirst.memory pa (read pa (by rw [List.flatMap_append]; exact List.mem_append_right _
                                     hit))
    obtain ⟨result, sameSecond, afterSecond⟩ :=
      (k c canReach).2 scS' scT' afterFirst.pair sSecond tSecond e₃ e₄ readsSecond
    refine ⟨result, ?_, afterSecond.pair,
            fun pa hit => afterSecond.memory pa (afterFirst.memory pa hit)⟩
    simp only [List.map_append, sameFirst, sameSecond]


theorem scopedCongr {α : Type} {scope : State → Prop} {m n : SailM α}
    (eq : ∀ s, scope s → m s = n s) (h : ScopedChecked scope n) : ScopedChecked scope m := by
  constructor
  · intro s t v hs ran
    rw [eq s hs] at ran
    exact h.1 hs ran
  · intro s t u v a b left right hs ht views ranLeft ranRight leftAppend rightAppend read
    rw [eq s hs] at ranLeft
    rw [eq t ht] at ranRight
    exact h.2 hs ht views ranLeft ranRight leftAppend rightAppend read


/-- Close the existing family-parametric walk claim from paired actual model execution. -/
theorem walkLeak_of_scopedTranslator (release scope : State → Prop)
    (inputs : ∀ s t, release s → Register.__tlb_enabled.get s.regs = false →
      featureAt s.regs .FEAT_RME = false → UserContentRegsEq s.regs t.regs → scope s ∧ scope t)
    (translate : ∀ va (acc : AccessDescriptor) aligned size, acc.el = EL0 →
      ScopedChecked scope (AArch64_TranslateAddress va acc aligned size)) :
    WalkLeakDetermined release := by
  intro s t va acc aligned size ad₁ ad₂ u v rel tlb rme el regs oracle occ ranLeft ranRight reads
  obtain ⟨scS, scT⟩ := inputs s t rel tlb rme regs
  have h := translate va acc aligned size el
  obtain ⟨l, elft⟩ := h.1 scS ranLeft
  obtain ⟨r, ergt⟩ := h.1 scT ranRight
  rw [eventDelta_of_appends elft] at reads ⊢
  rw [eventDelta_of_appends ergt]
  obtain ⟨result, events, output⟩ :=
    h.2 scS scT ⟨regs, oracle, occ⟩ ranLeft ranRight elft ergt reads
  exact ⟨result, events, output.pair.regs, output.pair.oracle, output.pair.occurrences,
         output.memory⟩
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 400000

def KeepsScope {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ {s t : State} {a : α}, scope s → m s = .ok a t → scope t

theorem scopedBind {α β : Type} {scope : State → Prop} {m : SailM α} {k : α → SailM β}
    (h : ScopedChecked scope m) (frame : KeepsScope scope m) (next : ∀ a, ScopedChecked scope (k a))
        :
    ScopedChecked scope (m >>= k) :=
  scopedBindWhen (reachable := fun _ => True) (fun hs ran => ⟨trivial, frame hs ran⟩) h
    (fun a _ => next a)

theorem keepsScopeBind {α β : Type} {scope : State → Prop} {m : SailM α} {k : α → SailM β}
    (h : KeepsScope scope m) (next : ∀ a, KeepsScope scope (k a)) : KeepsScope scope (m >>= k) := by
  intro s t v hs ran
  obtain ⟨a, mid, r₁, r₂⟩ := bind_success m k ran
  exact next a (h hs r₁) r₂

theorem scopedPure {α : Type} {scope : State → Prop} (a : α) :
    ScopedChecked scope (pure a : SailM α) ∧ KeepsScope scope (pure a : SailM α) :=
  ⟨checkedToScoped (pairedPure a), fun hs ran => (EStateM.Result.ok.inj ran).2 ▸ hs⟩

abbrev ScopedE {ε α : Type} (scope : State → Prop) (m : SailME ε α) :=
  ScopedChecked scope (ExceptT.run m) ∧ KeepsScope scope (ExceptT.run m)

theorem scopedBindE {ε α β : Type} {scope : State → Prop} {m : SailME ε α} {k : α → SailME ε β}
    (h : ScopedE scope m) (next : ∀ a, ScopedE scope (k a)) :
    ScopedE scope (m >>= k) := by
  have eq : ExceptT.run (m >>= k) = (ExceptT.run m >>= ExceptT.bindCont k) := rfl
  unfold ScopedE
  rw [eq]
  have combined (x : Except (Sail.Error exception ⊕ ε) α) :
      ScopedChecked scope (ExceptT.bindCont k x) ∧ KeepsScope scope (ExceptT.bindCont k x) := by
    cases x with
    | error e => exact scopedPure (Except.error e)
    | ok a => exact next a
  exact ⟨scopedBind h.1 h.2 (fun x => (combined x).1), keepsScopeBind h.2 (fun x => (combined x).2)⟩

theorem scopedRunE {α : Type} {scope : State → Prop} {m : SailME α α}
    (h : ScopedE scope m) : ScopedChecked scope (SailME.run m) := by
  unfold SailME.run PreSail.PreSailME.run
  refine scopedBind h.1 h.2 ?_
  rintro (e | a)
  · cases e with
    | inl err => exact checkedToScoped (checkedThrow err)
    | inr value => exact (scopedPure value).1
  · exact (scopedPure a).1

theorem scopedUntilE {ε α : Type} {scope : State → Prop} (fuel : Nat) (cond : α → SailME ε Bool)
    (step : α → SailME ε α) (hc : ∀ a, ScopedE scope (cond a)) (hs : ∀ a, ScopedE scope (step a))
    (init : α) : ScopedE scope (sailUntilFuelM fuel cond init step) := by
  induction fuel generalizing init with
  | zero =>
    simp only [sailUntilFuelM]
    refine ⟨checkedToScoped (checkedLiftE (checkedThrow _)), ?_⟩
    intro s t a sc ran
    cases ran
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine scopedBindE (hs init) fun state => scopedBindE (hc state) fun test => ?_
    cases test
    · exact ih state
    · exact scopedPure (Except.ok state)


theorem scopedLiftE {ε α : Type} {scope : State → Prop} {m : SailM α}
    (h : ScopedChecked scope m) (frame : KeepsScope scope m) :
    ScopedE scope (liftM m : SailME ε α) := by
  have eq : ExceptT.run (liftM m : SailME ε α) =
      (m >>= fun x => pure (Except.ok x : Except (Sail.Error exception ⊕ ε) α)) := by
    funext s
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
      Functor.map, EStateM.map, Bind.bind, EStateM.bind]
    cases m s <;> rfl
  unfold ScopedE
  rw [eq]
  exact ⟨scopedBind h frame (fun x => (scopedPure (Except.ok x)).1),
    keepsScopeBind frame (fun x => (scopedPure (Except.ok x)).2)⟩

theorem scopedMapE {ε α β : Type} {scope : State → Prop} (f : α → β) {m : SailME ε α}
    (h : ScopedE scope m) : ScopedE scope (f <$> m) := by
  have eq : ExceptT.run (f <$> m : SailME ε β) =
      (ExceptT.run m >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        pure (result.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1
    funext result
    cases result <;> rfl
  unfold ScopedE
  rw [eq]
  exact ⟨scopedBind h.1 h.2 (fun r => (scopedPure (r.map f)).1),
    keepsScopeBind h.2 (fun r => (scopedPure (r.map f)).2)⟩
end
