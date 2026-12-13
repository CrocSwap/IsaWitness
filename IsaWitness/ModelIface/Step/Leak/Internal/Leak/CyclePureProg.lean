/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CyclePure

import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg`: `Prog` structural induction closing
    `PurePublicStatePreserved`

Proves `prog_pure_publicStatePreserved`: any `Prog` whose `Calls` are all entry-guard calls
(`branchTargetException`, `fpAccessTrap`, `takeException`), whose `setRegs` footprints are all
EL0 user-content locations (`isUserContentFootprintLoc`), and whose `skip`/`peek`/`test`/`choose`
nodes depend only on public state (`PublicControlProg`) satisfies `PurePublicStatePreserved` —
discharging full `FormStepSound` via `pureOrEntryGuard_formStepSound`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-! ## 1. `occLabel` and `skipSites` preserve public state (`UserContentRegsEq` + `rest`) -/

/-- `PreSail.occLabel` reads/updates only `choiceOcc`: if two states agree on `rest`, they get
the exact same `ChoiceLabel` and preserve `UserContentRegsEq` and `rest`. -/
theorem occLabel_preserves_public (k : Nat) (s1 s2 : State)
    (hregs : UserContentRegsEq s1.regs s2.regs)
    (hrest : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2) :
    ∃ l s1' s2',
      (PreSail.occLabel k : SailM ChoiceLabel) s1 = .ok l s1' ∧
      (PreSail.occLabel k : SailM ChoiceLabel) s2 = .ok l s2' ∧
      UserContentRegsEq s1'.regs s2'.regs ∧
      { s1' with regs := s2'.regs, mem := s2'.mem, events := s2'.events } = s2' := by
  cases s1; cases s2; cases hrest
  exact ⟨_, _, _, rfl, rfl, hregs, rfl⟩

/-- `skipSites` over equal site lists preserves `UserContentRegsEq` and `rest`. -/
theorem skipSites_preserves_public (ks : List Nat) (s1 s2 t1 t2 : State)
    (hregs : UserContentRegsEq s1.regs s2.regs)
    (hrest : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2)
    (h1 : skipSites ks s1 = .ok () t1)
    (h2 : skipSites ks s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2 := by
  induction ks generalizing s1 s2 with
  | nil =>
    simp only [skipSites, pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    exact ⟨hregs, hrest⟩
  | cons k ks ih =>
    obtain ⟨l, u1, u2, ho1, ho2, hr', hrest'⟩ := occLabel_preserves_public k s1 s2 hregs hrest
    simp only [skipSites, bind, EStateM.bind, ho1] at h1
    simp only [skipSites, bind, EStateM.bind, ho2] at h2
    exact ih u1 u2 hr' hrest' h1 h2

/-! ## 2. `PublicControlProg` and full `Prog` structural induction -/

/-- Structural public-control discipline on a `Prog`: every `setRegs` writes only EL0 user-content
locations, and every `skip`/`peek`/`test`/`choose` branch depends only on public state. -/
def PublicControlProg : Prog → Prop
  | .done => True
  | .setRegs g fp _ k =>
      ((∀ l ∈ fp, isUserContentFootprintLoc l = true) ∨
        (∀ s1 s2, UserContentRegsEq s1.regs s2.regs →
          UserContentRegsEq (g s1 s1.regs) (g s2 s2.regs))) ∧
      PublicControlProg k
  | .bump _ k => PublicControlProg k
  | .skip ks k =>
      (∀ r1 r2, UserContentRegsEq r1 r2 → ks r1 = ks r2) ∧ PublicControlProg k
  | .peek f k =>
      (∀ r1 r2, UserContentRegsEq r1 r2 → f r1 = f r2) ∧ (∀ v, PublicControlProg (k v))
  | .choose _ u k =>
      (∀ l s1 s2 v1 v2, s1.choiceState = s2.choiceState →
        u.run l s1 = .ok v1 s1 → u.run l s2 = .ok v2 s2 → v1 = v2) ∧
      (∀ v, PublicControlProg (k v))
  | .test c t e =>
      (∀ s1 s2, UserContentRegsEq s1.regs s2.regs → c s1 = c s2) ∧
      PublicControlProg t ∧ PublicControlProg e
  | .call _ _ => True
  | .raise _ => True


theorem PublicControlProg.done : PublicControlProg .done := trivial

theorem PublicControlProg.setRegs_footprint {g : State → Regs → Regs} {fp : Footprint}
    {fr : ∀ s, fp.Frames (g s)} {k : Prog}
    (hfp : ∀ l ∈ fp, isUserContentFootprintLoc l = true) (hk : PublicControlProg k) :
    PublicControlProg (.setRegs g fp fr k) :=
  ⟨Or.inl hfp, hk⟩

theorem PublicControlProg.setRegs_preserves {g : State → Regs → Regs} {fp : Footprint}
    {fr : ∀ s, fp.Frames (g s)} {k : Prog}
    (hpres : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs →
      UserContentRegsEq (g s1 s1.regs) (g s2 s2.regs))
    (hk : PublicControlProg k) :
    PublicControlProg (.setRegs g fp fr k) :=
  ⟨Or.inr hpres, hk⟩

theorem PublicControlProg.bump {site : Nat} {k : Prog} (hk : PublicControlProg k) :
    PublicControlProg (.bump site k) := hk

theorem PublicControlProg.test {c : State → Bool} {t e : Prog}
    (hc : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → c s1 = c s2)
    (ht : PublicControlProg t) (he : PublicControlProg e) :
    PublicControlProg (.test c t e) :=
  ⟨hc, ht, he⟩

theorem PublicControlProg.call {α : Type} {c : State → Call α} {k : α → Prog} :
    PublicControlProg (.call c k) := trivial

theorem PublicControlProg.raise {e : State → exception} :
    PublicControlProg (.raise e) := trivial

/-- Full `Prog` structural induction discharging `PurePublicStatePreserved` for any
entry-guard-only, user-content-writing, public-control program. -/
private theorem prog_pure_publicStatePreserved_aux (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    (hpub : PublicControlProg p) :
    ∀ {r1 r2 : State → Prop} (s1 s2 t1 t2 : State),
      ProgSafeOn r1 p → ProgSafeOn r2 p → r1 s1 → r2 s2 →
      UserContentRegsEq s1.regs s2.regs →
      { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2 →
      p.run s1 = .ok () t1 →
      p.run s2 = .ok () t2 →
      UserContentRegsEq t1.regs t2.regs ∧
        { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2 := by
  induction p with
  | done =>
    intro r1 r2 s1 s2 t1 t2 _ _ _ _ hregs hrest h1 h2
    simp only [Prog.run, pure, EStateM.pure] at h1 h2
    cases h1; cases h2
    exact ⟨hregs, hrest⟩
  | setRegs g fp frames k ih =>
    cases hcalls with
    | setRegs hk =>
      rcases hpub with ⟨hfp, hpk⟩
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        set, MonadStateOf.set, EStateM.set] at h1 h2
      have hregs' : UserContentRegsEq (g s1 s1.regs) (g s2 s2.regs) :=
        hfp.elim (fun h => frames_userContent_preserves (frames s1) (frames s2) h hregs)
          (fun h => h s1 s2 hregs)
      have hrest' :
          { ({ s1 with regs := g s1 s1.regs } : State) with
            regs := g s2 s2.regs, mem := s2.mem, events := s2.events } =
          { s2 with regs := g s2 s2.regs } := by
        cases s1; cases s2; cases hrest; rfl
      exact ih hk hpk { s1 with regs := g s1 s1.regs } { s2 with regs := g s2 s2.regs }
        t1 t2 hs1 hs2 ⟨s1, hr1, rfl⟩ ⟨s2, hr2, rfl⟩ hregs' hrest' h1 h2
  | bump site k ih =>
    cases hcalls with
    | bump hk =>
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      obtain ⟨l, u1, u2, ho1, ho2, hr', hrest'⟩ :=
        occLabel_preserves_public site s1 s2 hregs hrest
      simp only [Prog.run, bind, EStateM.bind, ho1] at h1
      simp only [Prog.run, bind, EStateM.bind, ho2] at h2
      exact ih hk hpub u1 u2 t1 t2 hs1 hs2 ⟨s1, l, hr1, ho1⟩ ⟨s2, l, hr2, ho2⟩ hr' hrest' h1 h2
  | skip ks k ih =>
    cases hcalls with
    | skip hk =>
      rcases hpub with ⟨hks, hpk⟩
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
      rw [← hks s1.regs s2.regs hregs] at h2
      cases o1 : skipSites (ks s1.regs) s1 with
      | error e u => rw [o1] at h1; cases h1
      | ok a1 u1 =>
        cases o2 : skipSites (ks s1.regs) s2 with
        | error e u => rw [o2] at h2; cases h2
        | ok a2 u2 =>
          rw [o1] at h1; rw [o2] at h2
          obtain ⟨hr', hrest'⟩ :=
            skipSites_preserves_public (ks s1.regs) s1 s2 u1 u2 hregs hrest o1 o2
          have o2' : skipSites (ks s2.regs) s2 = .ok () u2 := by
            rw [← hks s1.regs s2.regs hregs]; exact o2
          exact ih hk hpk u1 u2 t1 t2 hs1 hs2 ⟨s1, hr1, o1⟩ ⟨s2, hr2, o2'⟩ hr' hrest' h1 h2
  | peek f k ih =>
    cases hcalls with
    | peek hk =>
      rcases hpub with ⟨hf, hpk⟩
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
      rw [← hf s1.regs s2.regs hregs] at h2
      exact ih (f s1.regs) (hk _) (hpk _) s1 s2 t1 t2 (hs1 _) (hs2 _)
        ⟨hr1, rfl⟩ ⟨hr2, (hf s1.regs s2.regs hregs).symm⟩ hregs hrest h1 h2
  | choose site u k ih =>
    cases hcalls with
    | choose hk =>
      rcases hpub with ⟨hdet, hpk⟩
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      obtain ⟨l, u1, u2, ho1, ho2, hr', hrest'⟩ :=
        occLabel_preserves_public site s1 s2 hregs hrest
      have hu : u.Safe := hs1.1 ⟨s1, hr1⟩
      obtain ⟨v1, hv1⟩ := undef_pure u hu l u1
      obtain ⟨v2, hv2⟩ := undef_pure u hu l u2
      have hcs : u1.choiceState = u2.choiceState := by cases u1; cases u2; cases hrest'; rfl
      have hveq : v1 = v2 := hdet l u1 u2 v1 v2 hcs hv1 hv2
      subst hveq
      simp only [Prog.run, bind, EStateM.bind, ho1, hv1] at h1
      simp only [Prog.run, bind, EStateM.bind, ho2, hv2] at h2
      exact ih v1 (hk v1) (hpk v1) u1 u2 t1 t2 (hs1.2 v1) (hs2.2 v1)
        ⟨s1, l, u1, hr1, ho1, hv1⟩ ⟨s2, l, u2, hr2, ho2, hv2⟩ hr' hrest' h1 h2
  | test c t' e' iht ihe =>
    cases hcalls with
    | test hct hce =>
      rcases hpub with ⟨hc, hpt, hpe⟩
      intro r1 r2 s1 s2 t1 t2 hs1 hs2 hr1 hr2 hregs hrest h1 h2
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1 h2
      rw [← hc s1 s2 hregs] at h2
      cases hb : c s1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exact ihe hce hpe s1 s2 t1 t2 hs1.2 hs2.2 ⟨hr1, hb⟩ ⟨hr2, (hc s1 s2 hregs).symm.trans hb⟩
            hregs hrest h1 h2
      · simp only [hb, ↓reduceIte] at h1 h2
        exact iht hct hpt s1 s2 t1 t2 hs1.1 hs2.1 ⟨hr1, hb⟩ ⟨hr2, (hc s1 s2 hregs).symm.trans hb⟩
            hregs hrest h1 h2
  | call c k _ =>
    cases hcalls with
    | call hmem _ =>
      intro r1 r2 s1 s2 t1 t2 _ _ _ _ _ _ h1 _
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h1
      cases o : (c s1).run s1 with
      | error e u => rw [o] at h1; cases h1
      | ok a u =>
        have hgc : isEntryGuardCall (c s1).kind = true :=
          List.all_eq_true.mp hguard (c s1).kind (hmem s1)
        exact False.elim (entryGuardCall_noOk (c s1) hgc s1 a u o)
  | raise e =>
    intro r1 r2 s1 s2 t1 t2 _ _ _ _ _ _ h1 _
    simp only [Prog.run] at h1
    cases h1

/-- Full `Prog` structural induction preserving public state for any entry-guard-only,
user-content-writing, public-control program on reached-safe execution pairs. -/
theorem prog_pure_publicStatePreserved (p : Prog) (cs : List CallKind)
    (hcalls : p.Calls cs) (hguard : cs.all isEntryGuardCall = true)
    (hpub : PublicControlProg p)
    (s1 s2 t1 t2 : State)
    (hs1 : ProgSafeOn (fun s => s = s1) p) (hs2 : ProgSafeOn (fun s => s = s2) p)
    (hregs : UserContentRegsEq s1.regs s2.regs)
    (hrest : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2)
    (h1 : p.run s1 = .ok () t1) (h2 : p.run s2 = .ok () t2) :
    UserContentRegsEq t1.regs t2.regs ∧
      { t1 with regs := t2.regs, mem := t2.mem, events := t2.events } = t2 :=
  prog_pure_publicStatePreserved_aux p cs hcalls hguard hpub s1 s2 t1 t2 hs1 hs2 rfl rfl hregs hrest
      h1 h2

/-- Full `FormStepSound` for any `.pureNoEvents` or `.pureEntryGuardOnly` form whose cases satisfy
`PublicControlProg` (discharges `cycleLeak`, `mem`, `UserContentRegsEq`, and `rest`). -/
theorem pureOrEntryGuard_formStepSound_of_publicControl {form : Form} (W : FormWitness form)
    (hpure : (classifyForm W).eventShape = .pureNoEvents ∨
      (classifyForm W).eventShape = .pureEntryGuardOnly)
    (hpub : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      PublicControlProg (c.prog real x)) :
    FormStepSound (classifyForm W) W :=
  pureOrEntryGuard_formStepSound W hpure fun c hc real _ x s1 s2 t1 t2 hs1 hs2 hregs hrest h1 h2 =>
    prog_pure_publicStatePreserved (c.prog real x) W.effects.calls
      (W.effects.calls_ok c hc real x) (pureOrEntryGuard_calls W hpure) (hpub c hc real x)
      s1 s2 t1 t2 hs1 hs2 hregs hrest h1 h2


end IsaWitness.Std.Leak
end
