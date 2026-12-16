/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.TwoRun

/-!
# `IsaWitness.Base.Tools.STwoRun`: state-invariant two-run combinators (D1678)

Mirrors `Base.Tools.TwoRun` for `SLab` / `SLow` / `SPairAt` / `SProgPair`,
allowing `State → Prop` invariants (such as `TablesPublic`) to be carried
through monadic sequencing, effect-program constructors, and lifted from
existing register-only `PairAt`/`PairM` facts (`SPairAt.ofPairAt`).

Convention (Reviewer-2 LOW-1): `S.lab.inv : Regs → Prop` carries the
register-level invariant (e.g. `NoBti`), while `S.sinv : State → Prop`
carries the state-level invariant (e.g. `TablesPublic` and memory/regime
conditions). Keep the two roles disjoint rather than duplicating `Lab.inv`
inside `sinv`.
-/

public section
namespace IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

variable {er : Event → Event}

/-! ## Labels & `SLow` -/

theorem SLab.Le.refl (S : SLab) : S.Le S := fun _ _ h => h

theorem SLab.Le.trans {S M N : SLab} (h₁ : S.Le M) (h₂ : M.Le N) : S.Le N :=
  fun s s' h => h₂ s s' (h₁ s s' h)

theorem SLow.withOcc {S : SLab} (hocc : SInvOccIndep S.sinv) {s s' : State}
    (h : SLow S s s') (f : _ → _) :
    SLow S { s with choiceOcc := f s.choiceOcc } { s' with choiceOcc := f s'.choiceOcc } :=
  ⟨h.1.withOcc f, hocc s f h.2.1, hocc s' f h.2.2⟩

theorem SLow.ofLab_iff (L : Lab) (s s' : State) :
    SLow (SLab.ofLab L) s s' ↔ Low L s s' :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, trivial⟩⟩

/-! ## Results -/

theorem SResRel.prefix {ε α β : Type} {Se S' : SLab} {V : α → β → Prop} {s t s' t' : State}
    {r : EStateM.Result ε State α} {r' : EStateM.Result ε State β}
    (h₁ : SameObs er s t s' t') (h₂ : SResRel er Se S' V t t' r r') :
    SResRel er Se S' V s s' r r' := by
  cases r with
  | ok a t₁ => cases r' with
    | ok b t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩
    | error e t₂ => exact h₂.elim
  | error e t₁ => cases r' with
    | ok b t₂ => exact h₂.elim
    | error e' t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩

theorem SResRel.mono {ε α β : Type} {Se S' Se₁ S₁ : SLab} {V W : α → β → Prop} {s s' : State}
    {r : EStateM.Result ε State α} {r' : EStateM.Result ε State β}
    (he : Se.Le Se₁) (hl : S'.Le S₁) (hv : ∀ a b, V a b → W a b)
    (h : SResRel er Se S' V s s' r r') : SResRel er Se₁ S₁ W s s' r r' := by
  cases r with
  | ok a t₁ => cases r' with
    | ok b t₂ => exact ⟨hv _ _ h.1, h.2.1, hl _ _ h.2.2⟩
    | error e t₂ => exact h.elim
  | error e t₁ => cases r' with
    | ok b t₂ => exact h.elim
    | error e' t₂ => exact ⟨h.1, h.2.1, he _ _ h.2.2⟩

/-! ## Lifting from Register-Only `PairAt` / `PairM` -/

/-- Lift a register-only `PairAt` fact to `SPairAt` whenever `m` and `m'`
    preserve the state invariants on both normal and error outcomes. -/
theorem SPairAt.ofPairAt {ε α β : Type} {Se S' : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {s s' : State}
    (hp : PairAt er Se.lab S'.lab V m m' s s')
    (hok : ∀ a t, m s = .ok a t → S'.sinv t)
    (hok' : ∀ b t', m' s' = .ok b t' → S'.sinv t')
    (herr : ∀ e t, m s = .error e t → Se.sinv t)
    (herr' : ∀ e' t', m' s' = .error e' t' → Se.sinv t') :
    SPairAt er Se S' V m m' s s' := by
  unfold SPairAt PairAt at *
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at hp
      exact ⟨hp.1, hp.2.1, ⟨hp.2.2, hok a t h₁, hok' b t' h₂⟩⟩
    | error e t' => rw [h₁, h₂] at hp; exact hp.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hp; exact hp.elim
    | error e' t' =>
      rw [h₁, h₂] at hp
      exact ⟨hp.1, hp.2.1, ⟨hp.2.2, herr e t h₁, herr' e' t' h₂⟩⟩

/-- Lift a register-only `PairM` fact to `SPairM` when `sinv` is preserved. -/
theorem SPairM.ofPairM {ε α β : Type} {S Se S' : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β}
    (hp : PairM er S.lab Se.lab S'.lab V m m')
    (hok : ∀ s a t, S.sinv s → m s = .ok a t → S'.sinv t)
    (hok' : ∀ s' b t', S.sinv s' → m' s' = .ok b t' → S'.sinv t')
    (herr : ∀ s e t, S.sinv s → m s = .error e t → Se.sinv t)
    (herr' : ∀ s' e' t', S.sinv s' → m' s' = .error e' t' → Se.sinv t') :
    SPairM er S Se S' V m m' :=
  fun s s' hs =>
    SPairAt.ofPairAt (hp s s' hs.1)
      (fun a t h => hok s a t hs.2.1 h) (fun b t' h => hok' s' b t' hs.2.2 h)
      (fun e t h => herr s e t hs.2.1 h) (fun e' t' h => herr' s' e' t' hs.2.2 h)

/-- Lift a register-only `PairM` when `S.sinv` depends only on registers in `R` and `mem`,
    and both `m` and `m'` preserve `Agree R` and `mem` on normal and error outcomes. -/
theorem SPairM.ofPairM_local {ε α β : Type} {S : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {R : List Loc}
    (hloc : ∀ s t : State, Agree R s.regs t.regs → s.mem = t.mem → S.sinv s → S.sinv t)
    (hp : PairM er S.lab S.lab S.lab V m m')
    (hok : ∀ s a t, S.sinv s → m s = .ok a t → Agree R s.regs t.regs ∧ s.mem = t.mem)
    (hok' : ∀ s' b t', S.sinv s' → m' s' = .ok b t' → Agree R s'.regs t'.regs ∧ s'.mem = t'.mem)
    (herr : ∀ s e t, S.sinv s → m s = .error e t → Agree R s.regs t.regs ∧ s.mem = t.mem)
    (herr' : ∀ s' e' t', S.sinv s' → m' s' = .error e' t' →
      Agree R s'.regs t'.regs ∧ s'.mem = t'.mem) :
    SPairM er S S S V m m' :=
  SPairM.ofPairM hp
    (fun s a t hs h => let ⟨hr, hm⟩ := hok s a t hs h; hloc s t hr hm hs)
    (fun s' b t' hs h => let ⟨hr, hm⟩ := hok' s' b t' hs h; hloc s' t' hr hm hs)
    (fun s e t hs h => let ⟨hr, hm⟩ := herr s e t hs h; hloc s t hr hm hs)
    (fun s' e' t' hs h => let ⟨hr, hm⟩ := herr' s' e' t' hs h; hloc s' t' hr hm hs)

/-- Conservative-extension equivalence at a state pair: at `sinv = True`
    (`SLab.ofLab`), `SPairAt` is equivalent to `PairAt`. -/
theorem SPairAt.ofLab_iff {ε α β : Type} {Le L' : Lab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {s s' : State} :
    SPairAt er (SLab.ofLab Le) (SLab.ofLab L') V m m' s s' ↔
      PairAt er Le L' V m m' s s' := by
  unfold SPairAt PairAt
  cases m s <;> cases m' s' <;>
    simp [SResRel, ResRel, SLow, SLab.ofLab]

/-- Conservative-extension equivalence for `SPairM` (Reviewer-2 WS1). -/
theorem SPairM.ofLab_iff {ε α β : Type} {L Le L' : Lab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} :
    SPairM er (SLab.ofLab L) (SLab.ofLab Le) (SLab.ofLab L') V m m' ↔
      PairM er L Le L' V m m' := by
  constructor
  · intro h s s' hs
    exact (SPairAt.ofLab_iff).mp (h s s' ((SLow.ofLab_iff L s s').mpr hs))
  · intro h s s' hs
    exact (SPairAt.ofLab_iff).mpr (h s s' ((SLow.ofLab_iff L s s').mp hs))

/-- Conservative-extension equivalence for `SProgPair` (Reviewer-2 WS1). -/
theorem SProgPair.ofLab_iff {L Le L' : Lab} {p q : Prog} :
    SProgPair er (SLab.ofLab L) (SLab.ofLab Le) (SLab.ofLab L') p q ↔
      ProgPair er L Le L' p q :=
  SPairM.ofLab_iff

/-! ## Sequencing -/

theorem SPairAt.pure {ε α β : Type} {Se S' : SLab} {V : α → β → Prop} {a : α} {b : β}
    {s s' : State} (hv : V a b) (hl : SLow S' s s') :
    SPairAt (ε := ε) er Se S' V (Pure.pure a) (Pure.pure b) s s' :=
  ⟨hv, SameObs.nil rfl rfl, hl⟩

theorem SPairAt.bind {ε α β γ δ : Type} {Se M S' : SLab} {V : α → β → Prop} {W : γ → δ → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β}
    {f : α → EStateM ε State γ} {f' : β → EStateM ε State δ} {s s' : State}
    (hm : SPairAt er Se M V m m' s s')
    (hf : ∀ a b t t', V a b → SLow M t t' → SPairAt er Se S' W (f a) (f' b) t t') :
    SPairAt er Se S' W (m >>= f) (m' >>= f') s s' := by
  unfold SPairAt at hm ⊢
  show SResRel er Se S' W s s' (EStateM.bind m f s) (EStateM.bind m' f' s')
  simp only [EStateM.bind]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at hm
      exact SResRel.prefix hm.2.1 (hf _ _ _ _ hm.1 hm.2.2)
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' => rw [h₁, h₂] at hm; exact hm

theorem SPairM.mono {ε α β : Type} {S₀ S Se S' Se₁ S₁ : SLab} {V W : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β}
    (h₀ : S₀.Le S) (he : Se.Le Se₁) (hl : S'.Le S₁) (hv : ∀ a b, V a b → W a b)
    (h : SPairM er S Se S' V m m') : SPairM er S₀ Se₁ S₁ W m m' :=
  fun s s' hs => SResRel.mono he hl hv (h s s' (h₀ s s' hs))

theorem SProgPair.mono {S₀ S Se S' Se₁ S₁ : SLab} {p q : Prog}
    (h₀ : S₀.Le S) (he : Se.Le Se₁) (hl : S'.Le S₁) (h : SProgPair er S Se S' p q) :
    SProgPair er S₀ Se₁ S₁ p q :=
  SPairM.mono h₀ he hl (fun _ _ h => h) h

/-! ## Draw sites -/

theorem SPairAt.occLabel {Se S : SLab} (hocc : SInvOccIndep S.sinv) {s s' : State}
    (n : Nat) (h : SLow S s s') :
    SPairAt er Se S Eq (PreSail.occLabel n : SailM ChoiceLabel) (PreSail.occLabel n) s s' := by
  have e : ∀ u : State, (PreSail.occLabel n : SailM ChoiceLabel) u =
      .ok (.occ n (u.choiceOcc.getD n 0))
        { u with choiceOcc := u.choiceOcc.insert n (u.choiceOcc.getD n 0 + 1) } := fun _ => rfl
  unfold SPairAt
  rw [e s, e s']
  exact ⟨by rw [h.1.occ], SameObs.nil rfl rfl,
    h.withOcc hocc (fun o => o.insert n (o.getD n 0 + 1))⟩

theorem SPairAt.skipSites {Se S : SLab} (hocc : SInvOccIndep S.sinv) (ks : List Nat) :
    ∀ {s s' : State}, SLow S s s' →
      SPairAt er Se S (fun _ _ => True) (skipSites ks) (skipSites ks) s s' := by
  induction ks with
  | nil => intro s s' h; exact SPairAt.pure trivial h
  | cons k ks ih =>
    intro s s' h
    exact SPairAt.bind (SPairAt.occLabel hocc k h) (fun _ _ _ _ _ ht => ih ht)

/-! ## Program constructors -/

theorem spair_done {S Se S' : SLab} (h : S.Le S') : SProgPair er S Se S' .done .done :=
  fun s s' hs => SPairAt.pure trivial (h s s' hs)

theorem spair_setRegs {S M Se S' : SLab} {g g' : State → Regs → Regs} {fp fp' : Footprint}
    {k k' : Prog}
    (hg : ∀ s s', SLow S s s' →
      SLow M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs })
    (hk : SProgPair er M Se S' k k') :
    SProgPair er S Se S' (.setRegs g fp k) (.setRegs g' fp' k') := by
  intro s s' hs
  show SResRel er Se S' _ s s' (k.run { s with regs := g s s.regs })
    (k'.run { s' with regs := g' s' s'.regs })
  exact SResRel.prefix (SameObs.nil rfl rfl) (hk _ _ (hg s s' hs))

theorem spair_bump {S Se S' : SLab} (hocc : SInvOccIndep S.sinv) {site : Nat} {k k' : Prog}
    (hk : SProgPair er S Se S' k k') :
    SProgPair er S Se S' (.bump site k) (.bump site k') :=
  fun _ _ hs => SPairAt.bind (SPairAt.occLabel hocc site hs) (fun _ _ _ _ _ ht => hk _ _ ht)

theorem spair_skip {S Se S' : SLab} (hocc : SInvOccIndep S.sinv) {ks ks' : Regs → List Nat}
    {k k' : Prog}
    (hks : ∀ s s', SLow S s s' → ks s.regs = ks' s'.regs) (hk : SProgPair er S Se S' k k') :
    SProgPair er S Se S' (.skip ks k) (.skip ks' k') := by
  intro s s' hs
  show SPairAt er Se S' _ (skipSites (ks s.regs) >>= fun _ => k.run)
    (skipSites (ks' s'.regs) >>= fun _ => k'.run) s s'
  rw [hks s s' hs]
  exact SPairAt.bind (SPairAt.skipSites hocc _ hs) (fun _ _ _ _ _ ht => hk _ _ ht)

theorem spair_peek {S Se S' : SLab} {α α' : Type} {V : α → α' → Prop}
    {f : Regs → α} {f' : Regs → α'} {k : α → Prog} {k' : α' → Prog}
    (hf : ∀ s s', SLow S s s' → V (f s.regs) (f' s'.regs))
    (hk : ∀ a b, V a b → SProgPair er S Se S' (k a) (k' b)) :
    SProgPair er S Se S' (.peek f k) (.peek f' k') :=
  fun s s' hs => hk _ _ (hf s s' hs) s s' hs

theorem spair_choose {S Se S' : SLab} (hocc : SInvOccIndep S.sinv) {α : Type} {site : Nat}
    {u : Undef α} {k k' : α → Prog}
    (hu : ∀ l s s', SLow S s s' → SPairAt er Se S Eq (u.run l) (u.run l) s s')
    (hk : ∀ v, SProgPair er S Se S' (k v) (k' v)) :
    SProgPair er S Se S' (.choose site u k) (.choose site u k') := by
  intro s s' hs
  refine SPairAt.bind (SPairAt.occLabel hocc site hs) (fun l l' t t' hl ht => ?_)
  subst hl
  refine SPairAt.bind (hu l t t' ht) (fun v v' w w' hv hw => ?_)
  subst hv
  exact hk v w w' hw

theorem spair_test {S Se S' : SLab} {c c' : State → Bool} {t e t' e' : Prog}
    (hc : ∀ s s', SLow S s s' → c s = c' s')
    (ht : SProgPair er S Se S' t t') (he : SProgPair er S Se S' e e') :
    SProgPair er S Se S' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show SPairAt er Se S' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  rw [hc s s' hs]
  cases c' s'
  · exact he s s' hs
  · exact ht s s' hs

theorem spair_test_false {S Se S' : SLab} {c c' : State → Bool} {t e t' e' : Prog}
    (hc : ∀ s : State, S.lab.inv s.regs → S.sinv s → c s = false)
    (hc' : ∀ s : State, S.lab.inv s.regs → S.sinv s → c' s = false)
    (he : SProgPair er S Se S' e e') :
    SProgPair er S Se S' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show SPairAt er Se S' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  rw [hc s hs.1.inv hs.2.1, hc' s' hs.1.inv' hs.2.2]
  exact he s s' hs

theorem spair_test_any {S Se S' : SLab} {c c' : State → Bool} {t e t' e' : Prog}
    (htt : SProgPair er S Se S' t t') (hte : SProgPair er S Se S' t e')
    (het : SProgPair er S Se S' e t') (hee : SProgPair er S Se S' e e') :
    SProgPair er S Se S' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show SPairAt er Se S' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  cases c s <;> cases c' s'
  · exact hee s s' hs
  · exact het s s' hs
  · exact hte s s' hs
  · exact htt s s' hs

theorem spair_call {S M Se S' : SLab} {α β : Type} {V : α → β → Prop}
    {c : State → Call α} {c' : State → Call β} {k : α → Prog} {k' : β → Prog}
    (hc : ∀ s s', SLow S s s' → SPairAt er Se M V (c s).run (c' s').run s s')
    (hk : ∀ a b, V a b → SProgPair er M Se S' (k a) (k' b)) :
    SProgPair er S Se S' (.call c k) (.call c' k') := by
  intro s s' hs
  show SPairAt er Se S' _ ((c s).run >>= fun v => (k v).run)
    ((c' s').run >>= fun v => (k' v).run) s s'
  exact SPairAt.bind (hc s s' hs) (fun _ _ _ _ hv ht => hk _ _ hv _ _ ht)

theorem spair_raise {S Se S' : SLab} {e e' : State → exception}
    (he : ∀ s s', SLow S s s' → e s = e' s') (hl : S.Le Se) :
    SProgPair er S Se S' (.raise e) (.raise e') := by
  intro s s' hs
  show SResRel er Se S' _ s s' (.error (Sail.Error.User (e s)) s)
    (.error (Sail.Error.User (e' s')) s')
  exact ⟨by rw [he s s' hs], SameObs.nil rfl rfl, hl s s' hs⟩

end IsaWitness.Std.TwoRun
