/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FormClass
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FormClassTable

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton`: Generic paired-cycle skeleton for
    `UserCycleLeakDetermined`

Family-agnostic, `Std`-only skeleton for proving `IsaWitness.Std.Leak.UserCycleLeakDetermined`:
* Append-only event-log prefix relation (`EventsPrefix`) and delta splitting (`eventDelta_append`).
* Trace-homomorphism lemmas (`nonDataReadBytes_append`, `contentWrittenBytes_append`,
  `dataVATrace_append`, `maintTrace_append`, `eraseValue_append`) and `LowEq` helpers.
* Per-action and per-form paired-cycle contracts (`ActionLeakPreserved`, `FormStepSound`).
* Seven-bucket `EventShape` dispatch over `releaseFormClassTable` (`formStepSound_of_buckets`)
  and top-level cycle assembly (`userCycleLeakDetermined_of_split`).
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `LowEq` projections and monotonicity -/

theorem LowEq.mono {D1 D2 : Nat → Prop} (hsub : ∀ pa, D1 pa → D2 pa)
    {s1 s2 : State} (h : LowEq D1 s1 s2) : LowEq D2 s1 s2 where
  regs := h.regs
  mem := fun pa hnd => h.mem pa (fun hd1 => hnd (hsub pa hd1))
  rest := h.rest

theorem LowEq.pc {D : Nat → Prop} {s1 s2 : State} (h : LowEq D s1 s2) :
    s1.regs._PC = s2.regs._PC :=
  userContentRegsEq_pc h.regs

theorem LowEq.choiceState {D : Nat → Prop} {s1 s2 : State} (h : LowEq D s1 s2) :
    s1.choiceState = s2.choiceState := by
  have := congrArg SequentialState.choiceState h.rest
  exact this

theorem LowEq.choiceOcc {D : Nat → Prop} {s1 s2 : State} (h : LowEq D s1 s2) :
    s1.choiceOcc = s2.choiceOcc := by
  have := congrArg SequentialState.choiceOcc h.rest
  exact this

/-! ## 2. Append-only event-log prefix and delta splitting -/

/-- `t.events` extends `s.events` by an appended list of events `δ`. -/
def EventsPrefix (s t : State) : Prop :=
  ∃ δ : List Event, t.events.toList = s.events.toList ++ δ

theorem EventsPrefix.refl (s : State) : EventsPrefix s s :=
  ⟨[], by simp⟩

theorem EventsPrefix.of_append {s t : State} {δ : List Event}
    (h : t.events.toList = s.events.toList ++ δ) : EventsPrefix s t :=
  ⟨δ, h⟩

theorem EventsPrefix.of_eq {s t : State} (h : t.events = s.events) : EventsPrefix s t :=
  ⟨[], by rw [h, List.append_nil]⟩

theorem EventsPrefix.trans {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    EventsPrefix s t := by
  rcases h1 with ⟨δ1, h1⟩
  rcases h2 with ⟨δ2, h2⟩
  exact ⟨δ1 ++ δ2, by rw [h2, h1, List.append_assoc]⟩

theorem eventDelta_of_append {s t : State} {δ : List Event}
    (h : t.events.toList = s.events.toList ++ δ) :
    eventDelta s t = δ := by
  unfold eventDelta
  rw [Array.toList_extract]
  rw [h]
  have hsz : s.events.size = s.events.toList.length := rfl
  have htsz : t.events.size = (s.events.toList ++ δ).length := by
    rw [← Array.length_toList, h]
  rw [htsz, hsz, List.extract_eq_take_drop, List.drop_left, List.length_append,
      Nat.add_sub_cancel_left]
  exact List.take_length

theorem EventsPrefix.eventDelta_append {s m t : State}
    (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    eventDelta s t = eventDelta s m ++ eventDelta m t := by
  rcases h1 with ⟨δ1, h1⟩
  rcases h2 with ⟨δ2, h2⟩
  have h12 : t.events.toList = s.events.toList ++ (δ1 ++ δ2) := by
    rw [h2, h1, List.append_assoc]
  rw [eventDelta_of_append h12, eventDelta_of_append h1, eventDelta_of_append h2]

theorem nonDataReadBytes_append (e1 e2 : List Event) :
    nonDataReadBytes (e1 ++ e2) = nonDataReadBytes e1 ++ nonDataReadBytes e2 := by
  simp [nonDataReadBytes, List.flatMap_append]

theorem contentWrittenBytes_append (e1 e2 : List Event) :
    contentWrittenBytes (e1 ++ e2) = contentWrittenBytes e1 ++ contentWrittenBytes e2 := by
  simp [contentWrittenBytes, List.flatMap_append]

theorem dataVATrace_append (e1 e2 : List Event) :
    dataVATrace (e1 ++ e2) = dataVATrace e1 ++ dataVATrace e2 := by
  simp [dataVATrace, List.filterMap_append]

theorem maintTrace_append (e1 e2 : List Event) :
    maintTrace (e1 ++ e2) = maintTrace e1 ++ maintTrace e2 := by
  simp [maintTrace, List.filterMap_append]

theorem eraseValue_append (e1 e2 : List Event) :
    (e1 ++ e2).map eraseValue = e1.map eraseValue ++ e2.map eraseValue :=
  List.map_append

/-- Two-stage `cycleLeak` equality from prefix/suffix erased-event agreement. -/
theorem cycleLeak_of_split {s1 m1 t1 s2 m2 t2 : State}
    (h1a : EventsPrefix s1 m1) (h1b : EventsPrefix m1 t1)
    (h2a : EventsPrefix s2 m2) (h2b : EventsPrefix m2 t2)
    (hpc : s1.regs._PC = s2.regs._PC)
    (ha : (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue)
    (hb : (eventDelta m1 t1).map eraseValue = (eventDelta m2 t2).map eraseValue) :
    cycleLeak s1 t1 = cycleLeak s2 t2 := by
  unfold cycleLeak
  rw [h1a.eventDelta_append h1b, h2a.eventDelta_append h2b,
    eraseValue_append, eraseValue_append, ha, hb, hpc]

/-! ## 3. Paired-cycle step contracts and 7-bucket `EventShape` dispatch -/

/-- Paired-cycle leakage and `LowEq` preservation contract for a `SailM Unit` action. -/
def ActionLeakPreserved (act : SailM Unit) : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
    LowEq D s1 s2 →
    act s1 = .ok () t1 →
    act s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    t1.regs._PC = t2.regs._PC →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

/-- Paired-cycle terminal-edge leakage contract for actions ending in Sail `.error`
(e.g. `Error_ExceptionTaken` or raw model errors, supporting `burn-5` `gap.c6-error`):
equal erased pre-error delta and equal post-`PSTATE.EL`. -/

theorem ActionLeakPreserved.intro {act : SailM Unit}
    (h : ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
      LowEq D s1 s2 →
      act s1 = .ok () t1 →
      act s2 = .ok () t2 →
      (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
      dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
      maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
      t1.regs._PC = t2.regs._PC →
      (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2) :
    ActionLeakPreserved act := h

theorem ActionLeakPreserved.elim {act : SailM Unit} (h : ActionLeakPreserved act)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (hlow : LowEq D s1 s2)
    (h1 : act s1 = .ok () t1)
    (h2 : act s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2))
    (hmaint : maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2))
    (hpc : t1.regs._PC = t2.regs._PC) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 :=
  h D s1 s2 t1 t2 hlow h1 h2 hpub hva hmaint hpc

def ActionErrorLeakPreserved (act : SailM Unit) : Prop :=
  ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (e1 e2 : Sail.Error exception),
    LowEq D s1 s2 →
    act s1 = .error e1 t1 →
    act s2 = .error e2 t2 →
    (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
    dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
    maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      t1.regs.PSTATE.EL = t2.regs.PSTATE.EL

/-! ## 3b. Reached-state `Prog` safety (`ProgSafeOn`) -/

/-- Pure syntactic safety of all `.choose` `Undef` leaves in a `Prog`, with zero state quantifiers.
    -/
def ProgUndefSafe : Prog → Prop
  | .done => True
  | .setRegs _ _ _ k => ProgUndefSafe k
  | .bump _ k => ProgUndefSafe k
  | .skip _ k => ProgUndefSafe k
  | .peek _ k => ∀ v, ProgUndefSafe (k v)
  | .choose _ u k => u.Safe ∧ ∀ v, ProgUndefSafe (k v)
  | .test _ t e => ProgUndefSafe t ∧ ProgUndefSafe e
  | .call _ k => ∀ v, ProgUndefSafe (k v)
  | .raise _ => True

/-- Reached-state safety of a `Prog` from states satisfying `reach`:
every `.choose` reached from `reach` uses a safe `Undef`, and every `.call` reached along
actually taken `.test` branches from `reach` produces a defined `Outcome`. Unlike global
`Prog.Safe`, `ProgSafeOn` never quantifies over untaken `.test` branches or raw states outside
the reachable envelope. -/
def ProgSafeOn : (State → Prop) → Prog → Prop
  | _, .done => True
  | reach, .setRegs g _ _ k =>
      ProgSafeOn (fun s' => ∃ s, reach s ∧ s' = { s with regs := g s s.regs }) k
  | reach, .bump site k =>
      ProgSafeOn (fun s' => ∃ s l, reach s ∧ (PreSail.occLabel site : SailM ChoiceLabel) s = .ok l
                  s') k
  | reach, .skip ks k =>
      ProgSafeOn (fun s' => ∃ s, reach s ∧ skipSites (ks s.regs) s = .ok () s') k
  | reach, .peek f k =>
      ∀ v, ProgSafeOn (fun s => reach s ∧ f s.regs = v) (k v)
  | reach, .choose site u k =>
      ((∃ s, reach s) → u.Safe) ∧
      ∀ v, ProgSafeOn (fun s' => ∃ s l u0, reach s ∧
        (PreSail.occLabel site : SailM ChoiceLabel) s = .ok l u0 ∧ u.run l u0 = .ok v s') (k v)
  | reach, .test c t e =>
      ProgSafeOn (fun s => reach s ∧ c s = true) t ∧
      ProgSafeOn (fun s => reach s ∧ c s = false) e
  | reach, .call c k =>
      (∀ s, reach s → (Outcome.of ((c s).run s)).isSome) ∧
      ∀ v, ProgSafeOn (fun s' => ∃ s, reach s ∧ (c s).run s = .ok v s') (k v)
  | _, .raise _ => True

theorem ProgSafeOn.mono {r1 r2 : State → Prop} {p : Prog}
    (hsub : ∀ s, r1 s → r2 s) (h : ProgSafeOn r2 p) : ProgSafeOn r1 p := by
  induction p generalizing r1 r2 with
  | done => trivial
  | setRegs g fp fr k ih =>
    exact ih (fun s' ⟨s, hs, heq⟩ => ⟨s, hsub s hs, heq⟩) h
  | bump site k ih =>
    exact ih (fun s' ⟨s, l, hs, ho⟩ => ⟨s, l, hsub s hs, ho⟩) h
  | skip ks k ih =>
    exact ih (fun s' ⟨s, hs, ho⟩ => ⟨s, hsub s hs, ho⟩) h
  | peek f k ih =>
    exact fun v => ih v (fun s ⟨hs, hv⟩ => ⟨hsub s hs, hv⟩) (h v)
  | choose site u k ih =>
    refine ⟨fun ⟨s, hs⟩ => h.1 ⟨s, hsub s hs⟩, fun v => ?_⟩
    exact ih v (fun s' ⟨s, l, u0, hs, ho, hu⟩ => ⟨s, l, u0, hsub s hs, ho, hu⟩) (h.2 v)
  | test c t e iht ihe =>
    exact ⟨iht (fun s ⟨hs, hc⟩ => ⟨hsub s hs, hc⟩) h.1,
           ihe (fun s ⟨hs, hc⟩ => ⟨hsub s hs, hc⟩) h.2⟩
  | call c k ih =>
    refine ⟨fun s hs => h.1 s (hsub s hs), fun v => ?_⟩
    exact ih v (fun s' ⟨s, hs, ho⟩ => ⟨s, hsub s hs, ho⟩) (h.2 v)
  | raise e => trivial

theorem ProgSafeOn.of_false {p : Prog} : ProgSafeOn (fun _ => False) p := by
  induction p with
  | done => trivial
  | setRegs _ _ _ _ ih =>
    dsimp only [ProgSafeOn]; exact ProgSafeOn.mono (fun _ ⟨_, hf, _⟩ => hf) ih
  | bump _ _ ih =>
    dsimp only [ProgSafeOn]; exact ProgSafeOn.mono (fun _ ⟨_, _, hf, _⟩ => hf) ih
  | skip _ _ ih =>
    dsimp only [ProgSafeOn]; exact ProgSafeOn.mono (fun _ ⟨_, hf, _⟩ => hf) ih
  | peek _ _ ih =>
    dsimp only [ProgSafeOn]; exact fun v => ProgSafeOn.mono (fun _ ⟨hf, _⟩ => hf) (ih v)
  | choose _ _ _ ih =>
    dsimp only [ProgSafeOn]
    exact ⟨fun ⟨_, hf⟩ => False.elim hf, fun v => ProgSafeOn.mono (fun _ ⟨_, _, _, hf, _, _⟩ => hf) (ih v)⟩
  | test _ _ _ iht ihe =>
    dsimp only [ProgSafeOn]
    exact ⟨ProgSafeOn.mono (fun _ ⟨hf, _⟩ => hf) iht, ProgSafeOn.mono (fun _ ⟨hf, _⟩ => hf) ihe⟩
  | call _ _ ih =>
    dsimp only [ProgSafeOn]
    exact ⟨fun _ hf => False.elim hf, fun v => ProgSafeOn.mono (fun _ ⟨_, hf, _⟩ => hf) (ih v)⟩
  | raise _ => trivial

theorem ProgSafeOn.of_safe {reach : State → Prop} {p : Prog} (h : p.Safe) : ProgSafeOn reach p := by
  induction h generalizing reach with
  | done => trivial
  | setRegs _ ih => exact ih
  | bump _ ih => exact ih
  | skip _ ih => exact ih
  | peek _ ih => exact fun v => ih v
  | choose hu _ ih => exact ⟨fun _ => hu, fun v => ih v⟩
  | test _ _ iht ihe => exact ⟨iht, ihe⟩
  | call hc _ ih => exact ⟨fun s _ => hc s, fun v => ih v⟩
  | raise => trivial

/-- Any `.ok` execution of a `ProgUndefSafe` program automatically satisfies `ProgSafeOn` at its
starting state (never quantifying over untaken `.test` branches or unreachable states). -/
theorem ProgSafeOn.of_ok {p : Prog} (hu : ProgUndefSafe p) {s t : State}
    (hrun : p.run s = .ok () t) : ProgSafeOn (fun s0 => s0 = s) p := by
  induction p generalizing s with
  | done => trivial
  | setRegs g fp fr k ih =>
    dsimp only [ProgSafeOn]
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set] at hrun
    exact ProgSafeOn.mono (fun s' ⟨s0, hs0, heq⟩ => by subst hs0; exact heq) (ih hu hrun)
  | bump site k ih =>
    dsimp only [ProgSafeOn]
    simp only [Prog.run, bind, EStateM.bind] at hrun
    cases ho : (PreSail.occLabel site : SailM ChoiceLabel) s with
    | error e u => rw [ho] at hrun; cases hrun
    | ok l u =>
      rw [ho] at hrun; dsimp only at hrun
      exact ProgSafeOn.mono (fun s' ⟨s0, l0, hs0, ho0⟩ => by
        subst hs0; rw [ho] at ho0; cases ho0; rfl) (ih hu hrun)
  | skip ks k ih =>
    dsimp only [ProgSafeOn]
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
    cases ho : skipSites (ks s.regs) s with
    | error e u => rw [ho] at hrun; cases hrun
    | ok a u =>
      rw [ho] at hrun; dsimp only at hrun
      exact ProgSafeOn.mono (fun s' ⟨s0, hs0, ho0⟩ => by
        subst hs0; rw [ho] at ho0; cases ho0; rfl) (ih hu hrun)
  | peek f k ih =>
    dsimp only [ProgSafeOn]
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
    intro v
    by_cases hv : f s.regs = v
    · subst hv
      exact ProgSafeOn.mono (fun s0 ⟨hs0, _⟩ => hs0) (ih (f s.regs) (hu (f s.regs)) hrun)
    · exact ProgSafeOn.mono (fun s0 ⟨hs0,
                                     hfv⟩ => by subst hs0
                                     exact False.elim (hv hfv)) ProgSafeOn.of_false
  | choose site u k ih =>
    dsimp only [ProgSafeOn]
    rcases hu with ⟨hus, huk⟩
    simp only [Prog.run, bind, EStateM.bind] at hrun
    cases ho : (PreSail.occLabel site : SailM ChoiceLabel) s with
    | error e u0 => rw [ho] at hrun; cases hrun
    | ok l u0 =>
      rw [ho] at hrun; dsimp only at hrun
      cases hru : u.run l u0 with
      | error e u1 => rw [hru] at hrun; cases hrun
      | ok v0 u1 =>
        rw [hru] at hrun; dsimp only at hrun
        refine ⟨fun _ => hus, fun v => ?_⟩
        by_cases hv : v0 = v
        · subst hv
          exact ProgSafeOn.mono (fun s' ⟨s0, l0, u0', hs0, ho0, hru0⟩ => by
            subst hs0; rw [ho] at ho0; cases ho0; rw [hru] at hru0; cases hru0; rfl)
            (ih v0 (huk v0) hrun)
        · exact ProgSafeOn.mono (fun s' ⟨s0, l0, u0', hs0, ho0, hru0⟩ => by
            subst hs0; rw [ho] at ho0; cases ho0; rw [hru] at hru0; cases hru0
            exact False.elim (hv rfl))
            ProgSafeOn.of_false
  | test c t' e' iht ihe =>
    dsimp only [ProgSafeOn]
    rcases hu with ⟨hut, hue⟩
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
    cases hc : c s
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun
      refine ⟨ProgSafeOn.mono (fun s0 ⟨hs0,
                                       hct⟩ => by subst hs0; rw [hc] at hct
                                       cases hct) ProgSafeOn.of_false,
              ProgSafeOn.mono (fun s0 ⟨hs0, _⟩ => hs0) (ihe hue hrun)⟩
    · simp only [hc, ↓reduceIte] at hrun
      refine ⟨ProgSafeOn.mono (fun s0 ⟨hs0, _⟩ => hs0) (iht hut hrun),
              ProgSafeOn.mono (fun s0 ⟨hs0,
                                       hcf⟩ => by subst hs0; rw [hc] at hcf
                                       cases hcf) ProgSafeOn.of_false⟩
  | call c k ih =>
    dsimp only [ProgSafeOn]
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hrun
    cases ho : (c s).run s with
    | error e u => rw [ho] at hrun; cases hrun
    | ok v0 u =>
      rw [ho] at hrun; dsimp only at hrun
      refine ⟨fun s0 hs0 => by subst hs0; rw [ho]; rfl, fun v => ?_⟩
      by_cases hv : v0 = v
      · subst hv
        exact ProgSafeOn.mono (fun s' ⟨s0, hs0, ho0⟩ => by
          subst hs0; rw [ho] at ho0; cases ho0; rfl) (ih v0 (hu v0) hrun)
      · exact ProgSafeOn.mono (fun s' ⟨s0, hs0, ho0⟩ => by
          subst hs0; rw [ho] at ho0; cases ho0; exact False.elim (hv rfl)) ProgSafeOn.of_false
  | raise e =>
    simp only [Prog.run] at hrun
    cases hrun

/-- Per-form paired-cycle soundness extending `FormClassRow`: every case of `W` preserves
paired-cycle leakage on any reached-safe execution pair `(s1, s2)` (scoped via `ProgSafeOn` to the
actual starting states, never quantifying over untaken branches or raw non-release states). -/
def FormStepSound {form : Form} (row : FormClassRow) (W : FormWitness form) : Prop :=
  row = classifyForm W ∧
  ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
    ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
        ProgSafeOn (fun s => s = s1) (c.prog real x) →
        ProgSafeOn (fun s => s = s2) (c.prog real x) →
        LowEq D s1 s2 →
        (c.prog real x).run s1 = .ok () t1 →
        (c.prog real x).run s2 = .ok () t2 →
        (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
        dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
        maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
        t1.regs._PC = t2.regs._PC →
        (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
          LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

theorem FormStepSound.of_action {form : Form} {row : FormClassRow} {W : FormWitness form}
    (hrow : row = classifyForm W)
    (hcases : ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
      ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        ActionLeakPreserved (c.prog real x).run) :
    FormStepSound row W :=
  ⟨hrow, fun c hc real _ x D s1 s2 t1 t2 _ _ hlow h1 h2 hpub hva hmaint hpc =>
    hcases c hc real x D s1 s2 t1 t2 hlow h1 h2 hpub hva hmaint hpc⟩

theorem FormStepSound.intro {form : Form} {row : FormClassRow} {W : FormWitness form}
    (hrow : row = classifyForm W)
    (hcases : ∀ (c : Case W.spec.Fields), c ∈ W.spec.cases →
      ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
        ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
          ProgSafeOn (fun s => s = s1) (c.prog real x) →
          ProgSafeOn (fun s => s = s2) (c.prog real x) →
          LowEq D s1 s2 →
          (c.prog real x).run s1 = .ok () t1 →
          (c.prog real x).run s2 = .ok () t2 →
          (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
          dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
          maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
          t1.regs._PC = t2.regs._PC →
          (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
            LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2) :
    FormStepSound row W :=
  ⟨hrow, hcases⟩

/-- Generic 7-bucket `EventShape` dispatch over all 235 admitted EL0 forms in
`releaseFormClassTable`: discharging each `EventShape` bucket closes `FormStepSound` for
every form in `releaseProjectionForms`. -/
theorem formStepSound_of_buckets
    (hPure : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly →
      FormStepSound (classifyForm W) W)
    (hDataMem : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .explicitDataMem →
      FormStepSound (classifyForm W) W)
    (hBranch : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .branchControl →
      FormStepSound (classifyForm W) W)
    (hSysReg : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .sysRegOrMaint →
      FormStepSound (classifyForm W) W)
    (hUserSys : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .userSysOrHint →
      FormStepSound (classifyForm W) W)
    (hTrap : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .trapOnly →
      FormStepSound (classifyForm W) W)
    (hBarrier : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .barrier →
      FormStepSound (classifyForm W) W)
    (hMixed : ∀ {form : Form} (W : FormWitness form),
      (classifyForm W).eventShape = .mixed →
      FormStepSound (classifyForm W) W)
    (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ row ∈ releaseFormClassTable,
      row.form = form ∧ ∃ W : FormWitness form, FormStepSound row W := by
  obtain ⟨row, hrow, hform, W, hcls, _⟩ := releaseFormClassTable_lookup form inRelease
  refine ⟨row, hrow, hform, W, ?_⟩
  subst hcls
  cases hshape : (classifyForm W).eventShape with
  | pureNoEvents => exact hPure W (.inl hshape)
  | pureEntryGuardOnly => exact hPure W (.inr hshape)
  | explicitDataMem => exact hDataMem W hshape
  | branchControl => exact hBranch W hshape
  | sysRegOrMaint => exact hSysReg W hshape
  | userSysOrHint => exact hUserSys W hshape
  | trapOnly => exact hTrap W hshape
  | barrier => exact hBarrier W hshape
  | mixed => exact hMixed W hshape

/-! ## 4. Top-level cycle assembly from prefix/fetch + execute/epilogue split -/

/-- Assemble `UserCycleLeakDetermined` from a two-stage split of `__TopLevel ()` into:
* Stage A (prefix + instruction fetch): produces equal erased events, preserves `LowEq D`
  (zero content writes), and emits no explicit data accesses or maintenance ops;
* Stage B (decode-execute + epilogue): satisfies `ActionLeakPreserved`. -/
theorem userCycleLeakDetermined_of_split {real : Type} [SailReal real]
    (hSplit : ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State),
      s1.regs.PSTATE.EL = 0#2 → Register.__tlb_enabled.get s1.regs = false →
      LowEq D s1 s2 →
      (__TopLevel (real := real) () : SailM Unit) s1 = .ok () t1 →
      (__TopLevel (real := real) () : SailM Unit) s2 = .ok () t2 →
      (∀ pa ∈ nonDataReadBytes (eventDelta s1 t1), ¬ D pa) →
      dataVATrace (eventDelta s1 t1) = dataVATrace (eventDelta s2 t2) →
      maintTrace (eventDelta s1 t1) = maintTrace (eventDelta s2 t2) →
      t1.regs._PC = t2.regs._PC →
      ∃ m1 m2 : State,
        EventsPrefix s1 m1 ∧ EventsPrefix m1 t1 ∧
        EventsPrefix s2 m2 ∧ EventsPrefix m2 t2 ∧
        (eventDelta s1 m1).map eraseValue = (eventDelta s2 m2).map eraseValue ∧
        LowEq D m1 m2 ∧
        dataVATrace (eventDelta s1 m1) = [] ∧
        dataVATrace (eventDelta s2 m2) = [] ∧
        maintTrace (eventDelta s1 m1) = [] ∧
        maintTrace (eventDelta s2 m2) = [] ∧
        (∃ actB : SailM Unit,
          ActionLeakPreserved actB ∧
          actB m1 = .ok () t1 ∧ actB m2 = .ok () t2)) :
    UserCycleLeakDetermined real := by
  intro D s1 s2 t1 t2 hel htlb hlow hrun1 hrun2 hnd hdata hmaint hpc_end
  obtain ⟨m1, m2, h1a, h1b, h2a, h2b, hevA, hlowM, hd1A, hd2A, hm1A, hm2A, actB, hB, hb1, hb2⟩ :=
    hSplit D s1 s2 t1 t2 hel htlb hlow hrun1 hrun2 hnd hdata hmaint hpc_end
  have hed1 := h1a.eventDelta_append h1b
  have hed2 := h2a.eventDelta_append h2b
  have hndB : ∀ pa ∈ nonDataReadBytes (eventDelta m1 t1), ¬ D pa := by
    intro pa hpa
    apply hnd pa
    rw [hed1, nonDataReadBytes_append]
    exact List.mem_append_right _ hpa
  have hdataB : dataVATrace (eventDelta m1 t1) = dataVATrace (eventDelta m2 t2) := by
    rw [hed1, hed2, dataVATrace_append, dataVATrace_append, hd1A, hd2A] at hdata
    exact hdata
  have hmaintB : maintTrace (eventDelta m1 t1) = maintTrace (eventDelta m2 t2) := by
    rw [hed1, hed2, maintTrace_append, maintTrace_append, hm1A, hm2A] at hmaint
    exact hmaint
  obtain ⟨hevB, hlowT⟩ := hB D m1 m2 t1 t2 hlowM hb1 hb2 hndB hdataB hmaintB hpc_end
  refine ⟨cycleLeak_of_split h1a h1b h2a h2b hlow.pc hevA hevB, ?_⟩
  refine hlowT.mono ?_
  intro pa hpa
  rcases hpa with hpa | hpa
  · exact .inl hpa
  · right
    rw [hed1, contentWrittenBytes_append]
    exact List.mem_append_right _ hpa


end IsaWitness.Std.Leak
end
