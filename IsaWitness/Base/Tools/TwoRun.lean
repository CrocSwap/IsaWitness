/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

/-!
# `IsaWitness.Base.Tools.TwoRun`: two-run combinators for effect programs (D1634)

The generic rules behind every per-class two-run lemma: event-observation algebra, sequencing
(`PairAt.bind`), monotonicity in the labels, and one rule per `Prog` constructor. The model's
primitives enter as hypotheses: an `Undef` draw (`pair_choose`) and a call (`pair_call`); their
two-run facts are proved in the model interface. A `test` on public data needs only the
branches to be related (`pair_test`); a `test` on secret data needs every pairing of branches
related (`pair_test_any`), the constant-time select shape.
-/

public section
namespace IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

variable {er : Event → Event}

/-! ## Observations -/

theorem SameObs.nil {s t s' t' : State} (h : t.events = s.events) (h' : t'.events = s'.events) :
    SameObs er s t s' t' :=
  ⟨[], [], by rw [h, List.append_nil], by rw [h', List.append_nil], rfl⟩

theorem SameObs.trans {s t u s' t' u' : State} (h₁ : SameObs er s t s' t')
    (h₂ : SameObs er t u t' u') : SameObs er s u s' u' := by
  obtain ⟨a, a', ha, ha', hm⟩ := h₁
  obtain ⟨b, b', hb, hb', hn⟩ := h₂
  refine ⟨a ++ b, a' ++ b', ?_, ?_, ?_⟩
  · rw [hb, ha, List.append_assoc]
  · rw [hb', ha', List.append_assoc]
  · rw [List.map_append, List.map_append, hm, hn]

/-! ## Labels -/

theorem Lab.Le.refl (L : Lab) : L.Le L := fun _ _ h => h

theorem Lab.Le.trans {L M N : Lab} (h₁ : L.Le M) (h₂ : M.Le N) : L.Le N :=
  fun s s' h => h₂ s s' (h₁ s s' h)

/-- Changing only the draw-occurrence counters, by the same function, keeps low equivalence. -/
theorem Low.withOcc {L : Lab} {s s' : State} (h : Low L s s') (f : _ → _) :
    Low L { s with choiceOcc := f s.choiceOcc } { s' with choiceOcc := f s'.choiceOcc } :=
  ⟨h.regs, h.choice, by rw [h.occ], h.mem, h.inv, h.inv'⟩

/-! ## Results -/

theorem ResRel.prefix {ε α β : Type} {Le L' : Lab} {V : α → β → Prop} {s t s' t' : State}
    {r : EStateM.Result ε State α} {r' : EStateM.Result ε State β}
    (h₁ : SameObs er s t s' t') (h₂ : ResRel er Le L' V t t' r r') :
    ResRel er Le L' V s s' r r' := by
  cases r with
  | ok a t₁ => cases r' with
    | ok b t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩
    | error e t₂ => exact h₂.elim
  | error e t₁ => cases r' with
    | ok b t₂ => exact h₂.elim
    | error e' t₂ => exact ⟨h₂.1, h₁.trans h₂.2.1, h₂.2.2⟩

theorem ResRel.mono {ε α β : Type} {Le L' Le₁ L₁ : Lab} {V W : α → β → Prop} {s s' : State}
    {r : EStateM.Result ε State α} {r' : EStateM.Result ε State β}
    (he : Le.Le Le₁) (hl : L'.Le L₁) (hv : ∀ a b, V a b → W a b)
    (h : ResRel er Le L' V s s' r r') : ResRel er Le₁ L₁ W s s' r r' := by
  cases r with
  | ok a t₁ => cases r' with
    | ok b t₂ => exact ⟨hv _ _ h.1, h.2.1, hl _ _ h.2.2⟩
    | error e t₂ => exact h.elim
  | error e t₁ => cases r' with
    | ok b t₂ => exact h.elim
    | error e' t₂ => exact ⟨h.1, h.2.1, he _ _ h.2.2⟩

/-! ## Sequencing -/

theorem PairAt.pure {ε α β : Type} {Le L' : Lab} {V : α → β → Prop} {a : α} {b : β}
    {s s' : State} (hv : V a b) (hl : Low L' s s') :
    PairAt (ε := ε) er Le L' V (Pure.pure a) (Pure.pure b) s s' :=
  ⟨hv, SameObs.nil rfl rfl, hl⟩

theorem PairAt.bind {ε α β γ δ : Type} {Le M L' : Lab} {V : α → β → Prop} {W : γ → δ → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β}
    {f : α → EStateM ε State γ} {f' : β → EStateM ε State δ} {s s' : State}
    (hm : PairAt er Le M V m m' s s')
    (hf : ∀ a b t t', V a b → Low M t t' → PairAt er Le L' W (f a) (f' b) t t') :
    PairAt er Le L' W (m >>= f) (m' >>= f') s s' := by
  unfold PairAt at hm ⊢
  show ResRel er Le L' W s s' (EStateM.bind m f s) (EStateM.bind m' f' s')
  simp only [EStateM.bind]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' =>
      rw [h₁, h₂] at hm
      exact ResRel.prefix hm.2.1 (hf _ _ _ _ hm.1 hm.2.2)
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' => rw [h₁, h₂] at hm; exact hm

theorem PairM.mono {ε α β : Type} {L₀ L Le L' Le₁ L₁ : Lab} {V W : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β}
    (h₀ : L₀.Le L) (he : Le.Le Le₁) (hl : L'.Le L₁) (hv : ∀ a b, V a b → W a b)
    (h : PairM er L Le L' V m m') : PairM er L₀ Le₁ L₁ W m m' :=
  fun s s' hs => ResRel.mono he hl hv (h s s' (h₀ s s' hs))

theorem ProgPair.mono {L₀ L Le L' Le₁ L₁ : Lab} {p q : Prog}
    (h₀ : L₀.Le L) (he : Le.Le Le₁) (hl : L'.Le L₁) (h : ProgPair er L Le L' p q) :
    ProgPair er L₀ Le₁ L₁ p q :=
  PairM.mono h₀ he hl (fun _ _ h => h) h

/-! ## Draw sites -/

theorem PairAt.occLabel {Le L : Lab} {s s' : State} (n : Nat) (h : Low L s s') :
    PairAt er Le L Eq (PreSail.occLabel n : SailM ChoiceLabel) (PreSail.occLabel n) s s' := by
  have e : ∀ u : State, (PreSail.occLabel n : SailM ChoiceLabel) u =
      .ok (.occ n (u.choiceOcc.getD n 0))
        { u with choiceOcc := u.choiceOcc.insert n (u.choiceOcc.getD n 0 + 1) } := fun _ => rfl
  unfold PairAt
  rw [e s, e s']
  exact ⟨by rw [h.occ], SameObs.nil rfl rfl, h.withOcc (fun o => o.insert n (o.getD n 0 + 1))⟩

theorem PairAt.skipSites {Le L : Lab} (ks : List Nat) :
    ∀ {s s' : State}, Low L s s' →
      PairAt er Le L (fun _ _ => True) (skipSites ks) (skipSites ks) s s' := by
  induction ks with
  | nil => intro s s' h; exact PairAt.pure trivial h
  | cons k ks ih =>
    intro s s' h
    exact PairAt.bind (PairAt.occLabel k h) (fun _ _ _ _ _ ht => ih ht)

/-! ## Program constructors -/

theorem pair_done {L Le L' : Lab} (h : L.Le L') : ProgPair er L Le L' .done .done :=
  fun s s' hs => PairAt.pure trivial (h s s' hs)

theorem pair_setRegs {L M Le L' : Lab} {g g' : State → Regs → Regs} {fp fp' : Footprint}
    {k k' : Prog}
    (hg : ∀ s s', Low L s s' →
      Low M { s with regs := g s s.regs } { s' with regs := g' s' s'.regs })
    (hk : ProgPair er M Le L' k k') :
    ProgPair er L Le L' (.setRegs g fp k) (.setRegs g' fp' k') := by
  intro s s' hs
  show ResRel er Le L' _ s s' (k.run { s with regs := g s s.regs })
    (k'.run { s' with regs := g' s' s'.regs })
  exact ResRel.prefix (SameObs.nil rfl rfl) (hk _ _ (hg s s' hs))

theorem pair_bump {L Le L' : Lab} {site : Nat} {k k' : Prog} (hk : ProgPair er L Le L' k k') :
    ProgPair er L Le L' (.bump site k) (.bump site k') :=
  fun _ _ hs => PairAt.bind (PairAt.occLabel site hs) (fun _ _ _ _ _ ht => hk _ _ ht)

theorem pair_skip {L Le L' : Lab} {ks ks' : Regs → List Nat} {k k' : Prog}
    (hks : ∀ s s', Low L s s' → ks s.regs = ks' s'.regs) (hk : ProgPair er L Le L' k k') :
    ProgPair er L Le L' (.skip ks k) (.skip ks' k') := by
  intro s s' hs
  show PairAt er Le L' _ (skipSites (ks s.regs) >>= fun _ => k.run)
    (skipSites (ks' s'.regs) >>= fun _ => k'.run) s s'
  rw [hks s s' hs]
  exact PairAt.bind (PairAt.skipSites _ hs) (fun _ _ _ _ _ ht => hk _ _ ht)

theorem pair_peek {L Le L' : Lab} {α α' : Type} {V : α → α' → Prop}
    {f : Regs → α} {f' : Regs → α'} {k : α → Prog} {k' : α' → Prog}
    (hf : ∀ s s', Low L s s' → V (f s.regs) (f' s'.regs))
    (hk : ∀ a b, V a b → ProgPair er L Le L' (k a) (k' b)) :
    ProgPair er L Le L' (.peek f k) (.peek f' k') :=
  fun s s' hs => hk _ _ (hf s s' hs) s s' hs

theorem pair_choose {L Le L' : Lab} {α : Type} {site : Nat} {u : Undef α} {k k' : α → Prog}
    (hu : ∀ l s s', Low L s s' → PairAt er Le L Eq (u.run l) (u.run l) s s')
    (hk : ∀ v, ProgPair er L Le L' (k v) (k' v)) :
    ProgPair er L Le L' (.choose site u k) (.choose site u k') := by
  intro s s' hs
  refine PairAt.bind (PairAt.occLabel site hs) (fun l l' t t' hl ht => ?_)
  subst hl
  refine PairAt.bind (hu l t t' ht) (fun v v' w w' hv hw => ?_)
  subst hv
  exact hk v w w' hw

theorem pair_test {L Le L' : Lab} {c c' : State → Bool} {t e t' e' : Prog}
    (hc : ∀ s s', Low L s s' → c s = c' s')
    (ht : ProgPair er L Le L' t t') (he : ProgPair er L Le L' e e') :
    ProgPair er L Le L' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show PairAt er Le L' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  rw [hc s s' hs]
  cases c' s'
  · exact he s s' hs
  · exact ht s s' hs

/-- A test the label's invariant decides `false` in both runs (e.g. no branch-target fault). -/
theorem pair_test_false {L Le L' : Lab} {c c' : State → Bool} {t e t' e' : Prog}
    (hc : ∀ s : State, L.inv s.regs → c s = false) (hc' : ∀ s : State, L.inv s.regs → c' s = false)
    (he : ProgPair er L Le L' e e') :
    ProgPair er L Le L' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show PairAt er Le L' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  rw [hc s hs.inv, hc' s' hs.inv']
  exact he s s' hs

/-- A test on secret data: every pairing of branches is related (constant-time select). -/
theorem pair_test_any {L Le L' : Lab} {c c' : State → Bool} {t e t' e' : Prog}
    (htt : ProgPair er L Le L' t t') (hte : ProgPair er L Le L' t e')
    (het : ProgPair er L Le L' e t') (hee : ProgPair er L Le L' e e') :
    ProgPair er L Le L' (.test c t e) (.test c' t' e') := by
  intro s s' hs
  show PairAt er Le L' _ (if c s then t.run else e.run) (if c' s' then t'.run else e'.run) s s'
  cases c s <;> cases c' s'
  · exact hee s s' hs
  · exact het s s' hs
  · exact hte s s' hs
  · exact htt s s' hs

theorem pair_call {L M Le L' : Lab} {α β : Type} {V : α → β → Prop}
    {c : State → Call α} {c' : State → Call β} {k : α → Prog} {k' : β → Prog}
    (hc : ∀ s s', Low L s s' → PairAt er Le M V (c s).run (c' s').run s s')
    (hk : ∀ a b, V a b → ProgPair er M Le L' (k a) (k' b)) :
    ProgPair er L Le L' (.call c k) (.call c' k') := by
  intro s s' hs
  show PairAt er Le L' _ ((c s).run >>= fun v => (k v).run) ((c' s').run >>= fun v => (k' v).run)
    s s'
  exact PairAt.bind (hc s s' hs) (fun _ _ _ _ hv ht => hk _ _ hv _ _ ht)

theorem pair_raise {L Le L' : Lab} {e e' : State → exception}
    (he : ∀ s s', Low L s s' → e s = e' s') (hl : L.Le Le) :
    ProgPair er L Le L' (.raise e) (.raise e') := by
  intro s s' hs
  show ResRel er Le L' _ s s' (.error (Sail.Error.User (e s)) s)
    (.error (Sail.Error.User (e' s')) s')
  exact ⟨by rw [he s s' hs], SameObs.nil rfl rfl, hl s s' hs⟩

/-- Every `Low` relation makes the oracle public (`CC-TR-UNKNOWN`): the claim condition is built
into the two-run rules, never discharged by them. -/
theorem oraclePublic (L : Lab) : OraclePublic L := fun _ _ h => ⟨h.choice, h.occ⟩

end IsaWitness.Std.TwoRun
