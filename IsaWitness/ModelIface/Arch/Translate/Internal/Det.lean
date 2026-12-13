module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Det
import IsaWitness.ModelIface.Arch.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import Lean

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# det_tac: lockstep two-run determinism

DetH m m' s0 R: from any two states with s0's registers, m and m' both fail, or both succeed
(changing only the
oracle occurrence counters) with R-related values. det_tac proves DetH goals by symbolic execution
of both programs in
lockstep: direct proof-term construction per bind/ite/pure/readReg rule, a depth-first worklist,
per-function cached
Eq lemmas (model functions whose own draws are dead), branch joins through EvalTo, register reads
resolved to
r.get s0.regs, and dead-branch pruning from hypotheses about s0 (facts such as EvalTo (f ()) s0 v or
register-field
equations). DetH.runVal turns a DetH lemma into a RegsRuns fact about a runVal query.
-/open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

-- CORE: two-run (relational) execution judgement. Oracle draws are keyed by (site, occurrence
-- counter), so two runs
-- of a query from states with equal registers can draw different values; `DetH` relates the two
-- results and lets one
-- tactic (`det_tac`) step both runs in lockstep, closing on equality of the fields the query
-- assigns.

theorem DetH.pure {α : Type} {v v' : α} {s0 : State} {R : α → α → Prop} (h : R v v') :
    DetH (Pure.pure v : SailM α) (Pure.pure v') s0 R :=
  fun t t' _ _ => .inl ⟨v, t, v', t', rfl, rfl, Frame.refl t, Frame.refl t', h⟩

theorem DetH.throw {α : Type} {e e' : Error exception} {s0 : State} {R : α → α → Prop} :
    DetH (MonadExcept.throw e : SailM α) (MonadExcept.throw e') s0 R :=
  fun t t' _ _ => .inr ⟨e, t, e', t', rfl, rfl⟩

theorem DetH.bind {α β : Type} {x x' : SailM α} {f f' : α → SailM β} {s0 : State} {Q : α → α → Prop}
    {R : β → β → Prop} (hx : DetH x x' s0 Q) (hf : ∀ a a', Q a a' → DetH (f a) (f' a') s0 R) :
    DetH (x >>= f) (x' >>= f') s0 R := by
  intro t t' ht ht'
  rcases hx t t' ht ht' with ⟨a, u, a', u', h1, h1', g, g', q⟩ | ⟨e, u, e', u', h1, h1'⟩
  · rcases hf a a' q u u' (by rw [g.1, ht]) (by rw [g'.1, ht']) with ⟨b, w, b', w', h2, h2', k, k',
      r⟩ |
      ⟨e, w, e', w', h2, h2'⟩
    · exact .inl ⟨b, w, b', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
        by simp only [Bind.bind, EStateM.bind, h1', h2'], g.trans k, g'.trans k', r⟩
    · exact .inr ⟨e, w, e', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
        by simp only [Bind.bind, EStateM.bind, h1', h2']⟩
  · exact .inr ⟨e, u, e', u', by simp only [Bind.bind, EStateM.bind, h1], by
      simp only [Bind.bind, EStateM.bind, h1']⟩

theorem DetH.ite {α : Type} {c : Prop} [Decidable c] {x x' y y' : SailM α} {s0 : State} {R : α → α →
    Prop}
    (hx : c → DetH x x' s0 R) (hy : ¬c → DetH y y' s0 R) :
    DetH (if c then x else y) (if c then x' else y') s0 R := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

theorem DetH.draw {α : Type} {x x' : SailM α} {s0 : State} (hx : FrameOk x) (hx' : FrameOk x') :
    DetH x x' s0 (fun _ _ => True) := fun t t' _ _ => by
  obtain ⟨v, u, h, g⟩ := hx t
  obtain ⟨v', u', h', g'⟩ := hx' t'
  exact .inl ⟨v, u, v', u', h, h', g, g', trivial⟩

theorem DetH.regsVal {α : Type} {m : SailM α} {s0 : State} (h : ∀ t t' : State, t.regs = t'.regs →
    ∃ v, m t = .ok v t ∧ m t' = .ok v t') : DetH m m s0 Eq := fun t t' ht ht' => by
  obtain ⟨v, h1, h2⟩ := h t t' (ht.trans ht'.symm)
  exact .inl ⟨v, t, v, t', h1, h2, Frame.refl t, Frame.refl t', rfl⟩

theorem DetH.readReg {α : Type} (r : RegisterRef Regs α) {s0 : State} :
    DetH (PreSail.readReg r : SailM α) (PreSail.readReg r) s0 Eq :=
  DetH.regsVal fun t t' h => ⟨r.get t.regs, rfl, by
    simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        Pure.pure,
      EStateM.pure, h]⟩

theorem DetH.mono {α : Type} {m m' : SailM α} {s0 : State} {R S : α → α → Prop} (h : DetH m m' s0 R)
    (hRS : ∀ a b, R a b → S a b) : DetH m m' s0 S := fun t t' ht ht' => by
  rcases h t t' ht ht' with ⟨v, u, v', u', h1, h2, g, g', r⟩ | hr
  · exact .inl ⟨v, u, v', u', h1, h2, g, g', hRS _ _ r⟩
  · exact .inr hr

theorem DetH.bindEq {α β : Type} {x : SailM α} {f f' : α → SailM β} {s0 : State} {R : β → β → Prop}
    (hx : DetH x x s0 Eq) (hf : ∀ a, DetH (f a) (f' a) s0 R) : DetH (x >>= f) (x >>= f') s0 R :=
  DetH.bind hx fun a _ h => h ▸ hf a

theorem DetH.bindAny {α β : Type} {x x' : SailM α} {f f' : α → SailM β} {s0 : State} {R : β → β →
    Prop}
    (hx : FrameOk x) (hx' : FrameOk x') (hf : ∀ a a', DetH (f a) (f' a') s0 R) : DetH (x >>= f) (x'
        >>= f') s0 R :=
  DetH.bind (DetH.draw hx hx') fun a a' _ => hf a a'

theorem DetH.assertT {c : Bool} {msg : String} {s0 : State} (hc : c = true) :
    DetH (ArmFull.assert c msg) (ArmFull.assert c msg) s0 Eq := by
  subst hc
  exact DetH.regsVal fun t t' _ =>
      ⟨(), by simp [ArmFull.assert, PreSail.assert, Pure.pure, EStateM.pure],
    by simp [ArmFull.assert, PreSail.assert, Pure.pure, EStateM.pure]⟩

theorem DetH.pureBind {α β : Type} {v v' : α} {f f' : α → SailM β} {s0 : State} {R : β → β → Prop}
    (h : DetH (f v) (f' v') s0 R) : DetH (Pure.pure v >>= f) (Pure.pure v' >>= f') s0 R := h

theorem DetH.bindAssoc {α β γ : Type} {x x' : SailM α} {g g' : α → SailM β} {f f' : β → SailM γ} {s0
    : State}
    {R : γ → γ → Prop} (h : DetH (x >>= fun a => g a >>= f) (x' >>= fun a => g' a >>= f') s0 R) :
    DetH ((x >>= g) >>= f) ((x' >>= g') >>= f') s0 R := by
  simpa only [bind_assoc] using h

theorem DetH.iteBind {α β : Type} {c : Prop} [Decidable c] {a b a' b' : SailM α} {f f' : α → SailM
    β} {s0 : State}
    {R : β → β → Prop} (h : DetH (if c then a >>= f else b >>= f) (if c then a' >>= f' else
        b' >>= f') s0 R) :
    DetH ((if c then a else b) >>= f) ((if c then a' else b') >>= f') s0 R := by
  by_cases hc : c
  · simp only [hc, ite_true] at h ⊢; exact h
  · simp only [hc, ite_false] at h ⊢; exact h

/-- An assertion on a value both runs computed alike: both pass or both fail. -/
theorem DetH.assert {c : Bool} {msg : String} {s0 : State} :
    DetH (ArmFull.assert c msg) (ArmFull.assert c msg) s0 Eq := by
  cases c
  · intro t t' _ _
    refine .inr ⟨.Assertion msg, t, .Assertion msg, t', ?_, ?_⟩ <;>
      simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ite_false] <;> rfl
  · exact DetH.assertT rfl

theorem DetH.assertBind {β : Type} {c : Bool} {msg : String} {f f' : Unit → SailM β} {s0 : State}
    {R : β → β → Prop} (h : c = true → DetH (f ()) (f' ()) s0 R) :
    DetH (ArmFull.assert c msg >>= f) (ArmFull.assert c msg >>= f') s0 R := by
  cases c
  · intro t t' _ _
    refine .inr ⟨.Assertion msg, t, .Assertion msg, t', ?_, ?_⟩ <;>
      simp only [ArmFull.assert, PreSail.assert, Bool.false_eq_true, ite_false] <;> rfl
  · exact DetH.bindEq (DetH.assertT rfl) fun _ => h rfl

theorem DetH.iteBindPos {α β : Type} {c : Prop} [Decidable c] {a b a' b' : SailM α} {f f' : α →
    SailM β}
    {s0 : State} {R : β → β → Prop} (hc : c) (h : DetH (a >>= f) (a' >>= f') s0 R) :
    DetH ((if c then a else b) >>= f) ((if c then a' else b') >>= f') s0 R := by
  rw [if_pos hc, if_pos hc]; exact h

theorem DetH.iteBindNeg {α β : Type} {c : Prop} [Decidable c] {a b a' b' : SailM α} {f f' : α →
    SailM β}
    {s0 : State} {R : β → β → Prop} (hc : ¬c) (h : DetH (b >>= f) (b' >>= f') s0 R) :
    DetH ((if c then a else b) >>= f) ((if c then a' else b') >>= f') s0 R := by
  rw [if_neg hc, if_neg hc]; exact h

theorem ite_eq_of_cases {α : Sort u} {c : Prop} [Decidable c] {x y z : α} (h1 : c → x = z) (h2 : ¬c
    → y = z) :
    ite c x y = z := by
  by_cases h : c
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h2 h

theorem DetH.map {α β : Type} {x x' : SailM α} {f f' : α → β} {s0 : State} {R : β → β → Prop}
    (h : DetH (x >>= fun a => Pure.pure (f a)) (x' >>= fun a => Pure.pure (f' a)) s0 R) :
    DetH (f <$> x) (f' <$> x') s0 R := by
  simpa only [map_eq_pure_bind] using h

theorem DetH.mapBind {α β γ : Type} {x x' : SailM α} {f f' : α → β} {k k' : β → SailM γ} {s0 :
    State}
    {R : γ → γ → Prop} (h : DetH (x >>= fun a => k (f a)) (x' >>= fun a => k' (f' a)) s0 R) :
    DetH ((f <$> x) >>= k) ((f' <$> x') >>= k') s0 R := by
  simpa only [map_eq_pure_bind, bind_assoc, pure_bind] using h

theorem EvalTo.pure {α : Type} (v : α) {s0 : State} : EvalTo (Pure.pure v : SailM α) s0 v :=
  fun t _ => ⟨t, rfl, Frame.refl t⟩

theorem EvalTo.readReg {α : Type} (r : RegisterRef Regs α) {s0 : State} :
    EvalTo (PreSail.readReg r : SailM α) s0 (r.get s0.regs) := fun t ht => ⟨t, by
  simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      Pure.pure,
    EStateM.pure, ht], Frame.refl t⟩

theorem EvalTo.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {a : α} {b : β}
    (hx : EvalTo x s0 a) (hf : EvalTo (f a) s0 b) : EvalTo (x >>= f) s0 b := fun t ht => by
  obtain ⟨u, h1, g⟩ := hx t ht
  obtain ⟨w, h2, k⟩ := hf u (by rw [g.1, ht])
  exact ⟨w, by simp only [Bind.bind, EStateM.bind, h1, h2], g.trans k⟩

theorem EvalTo.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s0 : State} {a b : α}
    (hx : c → EvalTo x s0 a) (hy : ¬c → EvalTo y s0 b) : EvalTo (if c then x else y) s0 (if c then a
        else b) := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

theorem EvalTo.assert {c : Bool} {msg : String} {s0 : State} (hc : c = true) :
    EvalTo (PreSail.assert c msg : SailM Unit) s0 () := fun t _ =>
        ⟨t, by subst hc; rfl, Frame.refl t⟩

theorem DetH.bindVal {α β : Type} {x x' : SailM α} {f f' : α → SailM β} {s0 : State} {v v' : α}
    {R : β → β → Prop} (hx : EvalTo x s0 v) (hx' : EvalTo x' s0 v') (hf : DetH (f v) (f' v') s0 R) :
    DetH (x >>= f) (x' >>= f') s0 R := by
  intro t t' ht ht'
  obtain ⟨u, h1, g⟩ := hx t ht
  obtain ⟨u', h1', g'⟩ := hx' t' ht'
  rcases hf u u' (by rw [g.1, ht]) (by rw [g'.1, ht']) with ⟨b, w, b', w', h2, h2', k, k', r⟩ |
    ⟨e, w, e', w', h2, h2'⟩
  · exact .inl ⟨b, w, b', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
      by simp only [Bind.bind, EStateM.bind, h1', h2'], g.trans k, g'.trans k', r⟩
  · exact .inr ⟨e, w, e', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
      by simp only [Bind.bind, EStateM.bind, h1', h2']⟩

/-- The consumer: a query whose two runs agree on `p` returns, from any state with `s0`'s registers,
the `p` of the
value `cfgAt` records (`runVal` at a state `s` with those registers). -/
theorem DetH.runVal {α β : Type} {m : SailM α} {s0 s : State} {p : α → β} (h : DetH m m s0 (fun a
    b => p a = p b))
    {v0 : α} (hv : runVal m s = some v0) (hs : s.regs = s0.regs) : RegsRuns m s0 (fun v =>
        p v = p v0) := by
  intro t ht
  unfold IsaWitness.Std.Translate.runVal at hv
  rcases h t s ht hs with ⟨v, u, v', u', h1, h2, g, _, r⟩ | ⟨_, _, _, _, _, h2⟩
  · refine ⟨v, u, h1, g, ?_⟩
    rw [h2] at hv
    cases hv
    exact r
  · rw [h2] at hv; cases hv

/-- From two-run agreement and one successful run at a state with `s0`'s registers, every run from
those registers
returns a value related to that run's. -/
theorem DetH.regsRuns {α : Type} {m : SailM α} {s0 s : State} {R : α → α → Prop} (h : DetH m m s0 R)
    {v0 : α} (hv : IsaWitness.Std.Translate.runVal m s = some v0) (hs : s.regs = s0.regs) :
    RegsRuns m s0 (fun v => R v v0) := by
  intro t ht
  unfold IsaWitness.Std.Translate.runVal at hv
  rcases h t s ht hs with ⟨v, u, v', u', h1, h2, g, _, r⟩ | ⟨_, _, _, _, _, h2⟩
  · refine ⟨v, u, h1, g, ?_⟩
    rw [h2] at hv
    cases hv
    exact r
  · rw [h2] at hv; cases hv

/-- Extension point: closes a relation goal `R v v'` at a leaf of `det_tac` that the built-in
closers leave.
Extend with `macro_rules | `(tactic| det_leaf) => `(tactic| ...)`; the rules are tried newest first.
-/
syntax "det_leaf" : tactic
macro_rules | `(tactic| det_leaf) => `(tactic| fail "det_leaf: no rule applies")

/-- Unfold the head model function of the left program of a `DetH` goal (both sides share it). -/
elab "det_unfold" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (m, _) := (do
      let args := ty.getAppArgs
      if ty.getAppFn.constName? == some ``DetH && args.size == 5 then some (args[1]!, args[2]!) else
          none)
    | throwError "det_unfold: not a DetH goal"
  let some c := m.getAppFn.constName? | throwError "det_unfold: head is not a constant"
  if c.getPrefix != `ArmFull.Functions && c.getPrefix != `ArmFull then
      throwError "det_unfold: not a model function {c}"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c):ident))

/-- Unfold an `undefined_*` / `__UNKNOWN_*` oracle-draw constructor at the head of a `FrameOk` /
  `Quiet` goal. -/
elab "undef_unfold" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let args := ty.getAppArgs
  let some hd := ty.getAppFn.constName? | throwError "undef_unfold: no head"
  unless (hd == ``FrameOk || hd == ``Quiet) && args.size ≥ 2 do
      throwError "undef_unfold: not FrameOk/Quiet"
  let some c :=
      args[1]!.getAppFn.constName? | throwError "undef_unfold: program head not a constant"
  let last := c.getString!
  unless last.startsWith "undefined_" || last.startsWith "__UNKNOWN_" do
      throwError "undef_unfold: {c} is not a draw"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c):ident))

/-- Beta-reduce the goal (fails if nothing changes). -/
elab "det_beta" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let ty' ← Lean.Core.betaReduce ty
  if ty' == ty then throwError "det_beta: no progress"
  Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq ty']

/-- `Quiet` of a composite oracle draw at fixed labels (closes or fails). -/
macro "quiet_draw" : tactic => `(tactic| focus (repeat (first
  | exact Quiet.pure _ | exact Quiet.bv _ _ | exact Quiet.intAt _ | exact Quiet.boolAt _
  | exact Quiet.pick _ _ _ | exact Quiet.fullAddress _ | exact Quiet.chooseAt _ _
  | refine Quiet.bind ?_ (fun _ => ?_) | undef_unfold | det_beta)) <;> done)

/-- `FrameOk` of a composite oracle draw (closes or fails). -/
macro "frame_draw_raw" : tactic => `(tactic| focus (repeat (first
  | exact FrameOk.occ
      _ | (refine FrameOk.ofQuiet ?_; quiet_draw) | refine FrameOk.bind ?_ (fun _ => ?_)
  | refine FrameOk.map _ ?_ | undef_unfold | det_beta)) <;> done)

/-- Is a model program an oracle draw (contains a labelled draw / `undefined_*` constructor)? -/
meta def isDrawProg (e : Lean.Expr) : Bool :=
  (e.find? fun x => match x.constName? with
    | some n => match n with
      | .str _ last =>
          last == "occLabel" || last.startsWith "undefined_" || last.startsWith "__UNKNOWN_" ||
          last == "chooseAt"
      | _ => false
    | none => false).isSome

/-- The last name component of an expression's head constant. -/
meta def headLast (e : Lean.Expr) : String :=
  match e.getAppFn.constName? with
  | some (.str _ last) => last
  | _ => ""

/-- Head-normalize both programs of a `DetH` goal (beta / zeta / iota / projections; with `delta`,
also unfold the
head definition). Fails if nothing changes. -/
meta def detNorm (delta : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let step (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
      let e1 ← Lean.Meta.whnfCore e.consumeMData
      if delta && e1 == e.consumeMData then
        match ← Lean.Meta.unfoldDefinition? e1 with
        | some e2 => Lean.Meta.whnfCore e2
        | none => pure e1
      else pure e1
    let m ← step args[1]!
    let m' ← step args[2]!
    if m == args[1]! && m' == args[2]! then throwError "det_norm: no progress"
    let ty' := Lean.mkAppN ty.getAppFn (args.set! 1 m |>.set! 2 m')
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq ty']

elab "det_norm" : tactic => detNorm false
elab "det_delta" : tactic => detNorm true

/-- Head-normalize the program of an `EvalTo` goal. -/
elab "eval_norm" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    unless args.size == 4 do throwError "eval_norm: not EvalTo"
    let x ← Lean.Meta.whnfCore args[1]!.consumeMData
    if x == args[1]! then throwError "eval_norm: no progress at {x.getAppFn}"
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq (Lean.mkAppN ty.getAppFn (args.set! 1
        x))]

/-- Is this a model function (one `det_tac` may cache or inline)? -/
meta def isModelFn (e : Lean.Expr) : Bool :=
  match e.getAppFn.constName? with
  | some n => n.getPrefix == `ArmFull.Functions || n.getPrefix == `ArmFull
  | none => false

/-- One syntactic evaluation step on an `EvalTo` goal, dispatched on the program head; a model call
is unfolded only
when `unfoldModel` is set (`eval_step!`), otherwise it fails (`eval_step`). -/
meta def evalStepCore (unfoldModel : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``EvalTo 4 do throwError "eval_step: not EvalTo"
  let x := ty.getAppArgs[1]!.consumeMData
  let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic
      t
  if x.isLet || x.isMData || x.isHeadBetaTarget then
    run (← `(tactic| eval_norm))
  else
    match x.getAppFn.constName? with
    | some ``Pure.pure => run (← `(tactic| exact EvalTo.pure _))
    | some ``Bind.bind => run (← `(tactic| apply EvalTo.bind))
    | some ``ite => run (← `(tactic| (apply EvalTo.ite <;> try intro)))
    | some n =>
      if headLast x == "readReg" then run (← `(tactic| exact EvalTo.readReg _))
      else if headLast x == "assert" then run (← `(tactic| exact EvalTo.assert (by
                                            first | rfl | decide | assumption | (simp_all; done))))
      else if isModelFn x then
        if unfoldModel then run (← `(tactic| unfold $(Lean.mkIdent n):ident))
        else throwError "eval_step: model call {n}"
      else run (← `(tactic| eval_norm))
    | none => run (← `(tactic| eval_norm))

elab "eval_step" : tactic => evalStepCore false
elab "eval_step!" : tactic => evalStepCore true

/-- Evaluate a register-reading branch to its value: depth-first, failing at the first step that
does not apply
(a model call, an oracle draw), so a failed join costs only the prefix it explored. -/
meta def evalTacCore (unfoldModel : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let g0 ← Lean.Elab.Tactic.getMainGoal
  let mut todo := [g0]
  let mut fuel := 5000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      let ty ← Lean.instantiateMVars (← g.getType)
      unless ty.isAppOfArity ``EvalTo 4 do todo := rest; continue
      let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <| evalStepCore unfoldModel)
      todo := gs ++ rest
  unless todo.isEmpty do throwError "eval_tac: out of fuel"
  Lean.Elab.Tactic.replaceMainGoal []

elab "eval_tac" : tactic => evalTacCore false
/-- `eval_tac` that also unfolds model calls: for register-only code with no oracle draws. -/
elab "eval_tac!" : tactic => evalTacCore true

syntax "det_step" : tactic

/-- Cache of auxiliary `DetH f f s0 Eq` theorems proved during this file, keyed by the abstracted
  statement. -/
meta initialize detCache : IO.Ref (Std.HashMap Lean.Expr Lean.Name) ← IO.mkRef {}
meta initialize detFail : IO.Ref (Std.HashSet Lean.Expr) ← IO.mkRef {}

meta initialize detAuxCounter : IO.Ref Nat ← IO.mkRef 0

/-- Prove a goal `DetH m m s0 Eq` (one shared model call) as a closed auxiliary theorem over its
free variables,
reusing an earlier one with the same statement. `tac` proves the abstracted statement. -/
meta def detCached (tac : Lean.Syntax) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let fvs := (Lean.collectFVars {} ty).fvarIds.map Lean.mkFVar
    -- (D617) abstract the local instances too (the section's [ForArch] umbrella is not free in the
    -- goal, but the
    -- sub-proof reaches Core facts through it)
    let insts := (← Lean.Meta.getLocalInstances).map (·.fvar) |>.filter (fun e =>
        e.isFVar && !fvs.contains e)
    let fvs := fvs ++ insts
    -- order free variables by their position in the local context
    let lctx ← Lean.getLCtx
    let fvs := fvs.qsort fun a b => (lctx.get! a.fvarId!).index < (lctx.get! b.fvarId!).index
    let stmt ← Lean.Meta.mkForallFVars fvs ty
    let stmt ← Lean.instantiateMVars stmt
    if stmt.hasMVar then throwError "det_cached: statement has metavariables"
    if (← detFail.get).contains stmt then throwError "det_cached: known not provable as Eq"
    let env ← Lean.getEnv
    let cached := match (← detCache.get)[stmt]? with
      | some n => if env.contains n then some n else none
      | none => none
    let name ← match cached with
      | some n => pure n
      | none =>
        -- prove in an empty context, so the aux theorem's statement is exactly `stmt`
        let mv ← Lean.Meta.withLCtx {} {} (Lean.Meta.mkFreshExprMVar stmt)
        let (_, mv') ← mv.mvarId!.introN fvs.size
        let rest ← Lean.Elab.Tactic.run mv' (Lean.Elab.Tactic.withoutRecover <|
            Lean.Elab.Tactic.evalTactic tac)
        unless rest.isEmpty do
          detFail.modify (·.insert stmt)
          let g0 := rest[0]!
          let why ← try
              let _ ← Lean.Elab.Tactic.run g0 (Lean.Elab.Tactic.withoutRecover <|
                  Lean.Elab.Tactic.evalTactic (← `(tactic| det_step)))
              pure m!"(det_step makes progress there)"
            catch e => pure e.toMessageData
          throwError "det_cached: sub-call not closed \
              at{Lean.indentD (Lean.MessageData.ofGoal g0)}\nbecause: {why}"
        let val ← Lean.instantiateMVars mv
        if val.hasMVar || val.hasSorry then
          detFail.modify (·.insert stmt)
          throwError "det_cached: sub-proof has unassigned metavariables"
        -- add the lemma with its known statement (no Meta-level re-inference of the proof's type)
        let base := ((← Lean.Elab.Term.getDeclName?).getD (← Lean.getEnv).mainModule) ++ `_detAux
        let mut i := (← detAuxCounter.get)
        while (← Lean.getEnv).contains (base.appendIndexAfter i) do i := i + 1
        detAuxCounter.set (i + 1)
        let n := base.appendIndexAfter i
        Lean.addDecl (.thmDecl { name := n, levelParams := [], type := stmt, value := val })
        detCache.modify (·.insert stmt n)
        pure n
    g.assign (Lean.mkAppN (Lean.mkConst name) fvs)
    Lean.Elab.Tactic.replaceMainGoal []

/-- `FrameOk` of an oracle draw; a large `undefined_*` record draw is proved once as a cached lemma.
  -/
elab "frame_draw" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let big := ty.isAppOfArity ``FrameOk 2 && (headLast ty.appArg!).startsWith "undefined_" &&
    (headLast ty.appArg!) != "undefined_bool_at" && (headLast ty.appArg!) !=
        "undefined_bitvector_at"
  if big then
    let saved ← Lean.Elab.Tactic.saveState
    try
      detCached (← `(tactic| frame_draw_raw))
      return
    catch _ => saved.restore (restoreInfo := false)
  Lean.Elab.Tactic.evalTactic (← `(tactic| frame_draw_raw))

syntax "det_tac" : tactic

meta initialize detTag : IO.Ref String ← IO.mkRef ""

/-- Model functions whose standalone `Eq`-determinism lemma failed (inline them instead). -/
meta initialize detFailFn : IO.Ref (Std.HashSet Lean.Name) ← IO.mkRef {}

meta initialize drawFreeCache : IO.Ref (Std.HashMap Lean.Name Bool) ← IO.mkRef {}

meta def isDrawName (n : Lean.Name) : Bool :=
  match n with
  | .str _ last =>
      last == "occLabel" || last.startsWith "undefined_" || last.startsWith "__UNKNOWN_" ||
      last == "chooseAt" || last == "choose"
  | _ => false

/-- Does model function `c` (transitively) never draw from the oracle? Memoized; recursion assumed
  draw-free. -/
meta partial def drawFree (c : Lean.Name) : Lean.MetaM Bool := do
  if let some b := (← drawFreeCache.get)[c]? then return b
  drawFreeCache.modify (·.insert c true)
  let env ← Lean.getEnv
  let r ← match env.find? c with
    | some (.defnInfo d) =>
      let cs := d.value.getUsedConstants
      if cs.any isDrawName then pure false
      else
        let mut ok := true
        for n in cs do
          if ok && (n.getPrefix == `ArmFull.Functions || n.getPrefix == `ArmFull) && n != c then
            if !(← drawFree n) then ok := false
        pure ok
    | some (.thmInfo _) => pure true
    | some (.ctorInfo _) => pure true
    | some (.recInfo _) => pure true
    | some (.inductInfo _) => pure true
    | _ => pure false
  drawFreeCache.modify (·.insert c r)
  return r

/-- Is a program purely an oracle draw (draw constructors and binds of them), hence `FrameOk`? -/
meta partial def isPureDraw (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn.constName? with
  | some n =>
    if isDrawName n then true
    else if n == ``Bind.bind && e.getAppNumArgs == 6 then
      let k := e.getAppArgs[5]!
      isPureDraw e.getAppArgs[4]! && (match k with | .lam _ _ b _ => isPureDraw b | _ => false)
    else if n == ``Pure.pure then true
    else false
  | none => false

/-- Beta-reduce the two programs of a `DetH` goal (cheap; no-op otherwise). -/
meta def betaDet (g : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let ty ← Lean.instantiateMVars (← g.getType)
  let args := ty.getAppArgs
  if ty.getAppFn.constName? == some ``DetH && args.size == 5 then
    let ty' := Lean.mkAppN ty.getAppFn (args.set! 1 args[1]!.headBeta |>.set! 2 args[2]!.headBeta)
    if ty' == ty then return g else g.replaceTargetDefEq ty'
  else return g

/-- Record Bool fact `b = v` (and what it implies about `!`, `&&`, `||` subterms). -/
meta def addFact (m : Std.HashMap Lean.Expr Bool) (b : Lean.Expr) (v : Bool) : Nat → Std.HashMap
    Lean.Expr Bool
  | 0 => m
  | fuel + 1 =>
    let m := m.insert b v
    if b.isAppOfArity ``not 1 then addFact m b.appArg! (!v) fuel
    else if v && b.isAppOfArity ``and 2 then
           addFact (addFact m b.appFn!.appArg! true fuel) b.appArg! true fuel
    else if !v && b.isAppOfArity ``or 2 then
           addFact (addFact m b.appFn!.appArg! false fuel) b.appArg! false fuel
    else m

meta def isBoolEq (t : Lean.Expr) : Bool :=
  t.isAppOfArity ``Eq 3 && t.appFn!.appFn!.appArg!.isConstOf ``Bool

/-- Known Bool facts from the local context: atom ↦ value. -/
meta def boolFacts : Lean.MetaM (Std.HashMap Lean.Expr Bool) := do
  let mut m : Std.HashMap Lean.Expr Bool := {}
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    if isBoolEq t then
      let b := t.appFn!.appArg!; let r := t.appArg!
      if r.isConstOf ``Bool.true then m := addFact m b true 8
      else if r.isConstOf ``Bool.false then m := addFact m b false 8
    else if t.isAppOfArity ``Not 1 && isBoolEq t.appArg! then
      let u := t.appArg!
      let b := u.appFn!.appArg!; let r := u.appArg!
      if r.isConstOf ``Bool.true then m := addFact m b false 8
      else if r.isConstOf ``Bool.false then m := addFact m b true 8
  return m

/-- Evaluate a Bool expression from facts, connectives, and (closed, small) computation. -/
meta partial def boolEval (fs : Std.HashMap Lean.Expr Bool) (e : Lean.Expr) : Lean.MetaM (Option
    Bool) := do
  if let some v := fs[e]? then return some v
  let e' ← Lean.Meta.whnfCore e
  if e' != e then return ← boolEval fs e'
  if let some v := fs[e]? then return some v
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  if e.isAppOfArity ``not 1 then return (← boolEval fs e.appArg!).map (!·)
  if e.isAppOfArity ``and 2 then
    let a ← boolEval fs e.appFn!.appArg!
    if a == some false then return some false
    let b ← boolEval fs e.appArg!
    if b == some false then return some false
    if a == some true && b == some true then return some true
    return none
  if e.isAppOfArity ``or 2 then
    let a ← boolEval fs e.appFn!.appArg!
    if a == some true then return some true
    let b ← boolEval fs e.appArg!
    if b == some true then return some true
    if a == some false && b == some false then return some false
    return none
  if !e.hasFVar && !e.hasMVar && e.approxDepth < 40 then
    try
      let r ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf e
      if r.isConstOf ``Bool.true then return some true
      if r.isConstOf ``Bool.false then return some false
    catch _ => pure ()
  return none

/-- Evaluate a branch condition `b = true` (or its negation). -/
meta partial def propEval (fs : Std.HashMap Lean.Expr Bool) (c : Lean.Expr) : Lean.MetaM (Option
    Bool) := do
  if isBoolEq c then
    let some v ← boolEval fs c.appFn!.appArg! | return none
    let r := c.appArg!
    if r.isConstOf ``Bool.true then return some v
    if r.isConstOf ``Bool.false then return some (!v)
    return none
  if c.isAppOfArity ``Not 1 then return (← propEval fs c.appArg!).map (!·)
  return none

/-- Close goal `g` whose newest hypothesis `h` contradicts the Bool facts: prove `False` in a small
side goal
(only the Bool-fact hypotheses and `h`), by `simp` with `decide`. -/
meta def closeDead (g : Lean.MVarId) (h : Lean.FVarId) : Lean.Elab.Tactic.TacticM Unit :=
    g.withContext do
  let mut hs : Array Lean.Expr := #[]
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail || d.fvarId == h then continue
    let t ← Lean.instantiateMVars d.type
    let judg := t.find? (fun e =>
        e.isConstOf ``DetH || e.isConstOf ``EvalTo || e.isConstOf ``FrameOk) |>.isSome
    let isFact := !judg && (← Lean.Meta.isProp t)
    if isFact && t.approxDepth < 30 then hs := hs.push d.toExpr
  hs := hs.push (Lean.mkFVar h)
  let mut tgt := Lean.mkConst ``False
  for e in hs.reverse do tgt := Lean.mkForall `h .default (← Lean.Meta.inferType e) tgt
  let side ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar tgt
  let rest ← Lean.Elab.Tactic.run side.mvarId! (Lean.Elab.Tactic.withoutRecover <|
      Lean.Elab.Tactic.evalTactic (← `(tactic|
    (intros; first | (simp (config := { decide := true }) [*] at *; done)
                   | (simp_all (config := { decide := true }); done) | skip))))
  unless rest.isEmpty do
      throwError "closeDead: side goal not closed{Lean.indentD (Lean.MessageData.ofGoal rest[0]!)}"
  g.assign (← Lean.Meta.mkAppOptM ``False.elim #[← g.getType, Lean.mkAppN side hs])

/-- A hypothesis `h : EvalTo x s0 v` in the local context for this exact program `x`. -/
meta def findEvalFact (x s0 : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    if t.isAppOfArity ``EvalTo 4 then
      let a := t.getAppArgs
      if a[1]! == x && a[2]! == s0 then return some (d.toExpr, a[3]!)
  return none

/-- Prove proposition `p` from the small Prop hypotheses in context (simp with decide), if possible.
  -/
meta def proveFact (p : Lean.Expr) : Lean.Elab.Tactic.TacticM (Option Lean.Expr) := do
  let mut hs : Array Lean.Expr := #[]
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    let judg := t.find? (fun e =>
        e.isConstOf ``DetH || e.isConstOf ``EvalTo || e.isConstOf ``FrameOk) |>.isSome
    if !judg && (← Lean.Meta.isProp t) && t.approxDepth < 30 then hs := hs.push d.toExpr
  let mut tgt := p
  for e in hs.reverse do tgt := Lean.mkForall `h .default (← Lean.Meta.inferType e) tgt
  let side ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar tgt
  let saved ← Lean.saveState
  try
    let rest ← Lean.Elab.Tactic.run side.mvarId! (Lean.Elab.Tactic.withoutRecover <|
        Lean.Elab.Tactic.evalTactic (← `(tactic|
      (intros; try (simp (config := { decide := true }) [*] at *)))))
    if rest.isEmpty then return some (Lean.mkAppN side hs)
    saved.restore; return none
  catch _ => saved.restore; return none

/-- Push an `ite` over two applications of the same structure constructor into the fields:
`ite c (C a₁ …) (C b₁ …) = C (ite c a₁ b₁) …` (fields equal in both branches are kept as is),
recursively, with a
proof. Returns `none` when nothing changes. Lets a field projection of a joined record reduce
without the fields the
branches leave untouched. -/
meta partial def pushIte (e : Lean.Expr) : Lean.Elab.Tactic.TacticM (Option (Lean.Expr × Lean.Expr))
    := do
  unless e.isAppOfArity ``ite 5 do return none
  let .const _ us := e.getAppFn | return none
  let a := e.getAppArgs
  let (τ, c, inst, t, f) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!)
  let rt ← pushIte t
  let rf ← pushIte f
  let t' := rt.map (·.1) |>.getD t
  let f' := rf.map (·.1) |>.getD f
  let ptt ← match rt with | some (_, p) => pure p | none => Lean.Meta.mkEqRefl t
  let pff ← match rf with | some (_, p) => pure p | none => Lean.Meta.mkEqRefl f
  let iteF := Lean.mkApp3 (Lean.mkConst ``ite us) τ c inst
  let step1 ← Lean.Meta.mkCongr (← Lean.Meta.mkCongrArg iteF ptt) pff
  let e1 := Lean.mkApp2 iteF t' f'
  -- same constructor on both sides?
  let env ← Lean.getEnv
  let ctor? := match t'.getAppFn.constName?, f'.getAppFn.constName? with
    | some n1, some n2 =>
        if n1 == n2 then (match env.find? n1 with | some (.ctorInfo ci) => some ci | _ => none) else
        none
    | _, _ => none
  match ctor? with
  | some ci =>
    let ta := t'.getAppArgs; let fa := f'.getAppArgs
    if ta.size != ci.numParams + ci.numFields || fa.size != ta.size then
      return if rt.isSome || rf.isSome then some (e1, step1) else none
    let mut args : Array Lean.Expr := #[]
    for i in [:ta.size] do
      if i < ci.numParams || ta[i]! == fa[i]! then args := args.push ta[i]!
      else
        let fty ← Lean.Meta.inferType ta[i]!
        let lvl ← Lean.Meta.getLevel fty
        args := args.push (Lean.mkApp5 (Lean.mkConst ``ite [lvl]) fty c inst ta[i]! fa[i]!)
    let e2 := Lean.mkAppN t'.getAppFn args
    -- `t' = e2` under `c`, `f' = e2` under `¬c`: field-wise congruence with `if_pos` / `if_neg`
    let branch (pos : Bool) (side : Array Lean.Expr) : Lean.MetaM Lean.Expr := do
      let hty := if pos then c else Lean.mkNot c
      Lean.Meta.withLocalDeclD `h hty fun h => do
        let mut acc ← Lean.Meta.mkEqRefl (Lean.mkAppN t'.getAppFn (ta.extract 0 ci.numParams))
        for i in [ci.numParams:ta.size] do
          let pi ← if ta[i]! == fa[i]! then Lean.Meta.mkEqRefl side[i]! else do
            let fty ← Lean.Meta.inferType ta[i]!
            let lvl ← Lean.Meta.getLevel fty
            let ax := Lean.mkAppN (Lean.mkConst (if pos then ``if_pos else ``if_neg) [lvl]) #[c,
                inst, h, fty, ta[i]!, fa[i]!]
            Lean.Meta.mkEqSymm ax
          acc ← Lean.Meta.mkCongr acc pi
        Lean.Meta.mkLambdaFVars #[h] acc
    let h1 ← branch true ta
    let h2 ← branch false fa
    let step2 := Lean.mkAppN (Lean.mkConst ``ite_eq_of_cases us) #[τ, c, inst, t', f', e2, h1, h2]
    return some (e2, ← Lean.Meta.mkEqTrans step1 step2)
  | none => return if rt.isSome || rf.isSome then some (e1, step1) else none

/-- Apply lemma `c` to the explicit implicit-argument list `args`, assigning the main goal directly
(no
unification against the goal); the remaining binders become new goals, the i-th introducing
`intros[i]` names. -/
meta def applyDirect (c : Lean.Name) (args : Array Lean.Expr) (intros : Array Nat) (prune : Bool :=
    false) :
    Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    -- (D617) a lemma may take the section's [ForArch] umbrella (include hMF); `args` are its own
    -- arguments:
    -- the umbrella positions come from the declared type (closed binders), filled by one synthesis
    let ci ← Lean.getConstInfo c
    let mut ty0 := ci.type
    let mut full : Array Lean.Expr := #[]
    let mut k := 0
    let mut inst : Option Lean.Expr := none
    while k < args.size do
      match ty0 with
      | .forallE _ d b bi =>
        if bi.isInstImplicit && d.getAppFn.constName? == some
            ``IsaWitness.ModelIface.ModelFacts.ForArch then
          if inst.isNone then inst := some (← Lean.Meta.synthInstance d)
          full := full.push inst.get!
        else
          full := full.push args[k]!; k := k + 1
        ty0 := b
      | _ => full := full ++ args[k:]; k := args.size
    let e := Lean.mkAppN (Lean.mkConst c) full
    let ty ← Lean.Meta.inferType e
    let (ms, _, _) ← Lean.Meta.forallMetaBoundedTelescope ty intros.size .syntheticOpaque
    g.assign (Lean.mkAppN e ms)
    let mut gs : Array Lean.MVarId := #[]
    let fs ← if prune then boolFacts else pure {}
    for i in [:ms.size] do
      let mut gi := ms[i]!.mvarId!
      let mut hNew : Option Lean.FVarId := none
      if intros[i]! > 0 then
        let (fvs, g') ← gi.introNP intros[i]!
        gi := g'; hNew := fvs.back?
      gi ← betaDet gi
      let mut dead := false
      if prune then
        if let some h := hNew then
          let v ← gi.withContext do propEval fs (← Lean.instantiateMVars (← h.getType))
          if v.isNone && (← Lean.getBoolOption `trace.det) then
            gi.withContext do Lean.logInfo m!"det_tac: undetermined {← h.getType}"
          if v == some false then
            try closeDead gi h; dead := true
            catch ex => Lean.logInfo m!"det_tac: dead branch not closed: {ex.toMessageData}"
          else if v.isNone then
            -- a register-dependent condition: the statement's facts about `s0` may refute it
            let c ← gi.withContext do Lean.instantiateMVars (← h.getType)
            let gty ← gi.withContext do Lean.instantiateMVars (← gi.getType)
            let s0 := if gty.getAppNumArgs == 5 then gty.getAppArgs[3]! else Lean.mkConst ``Unit
            let regsDep := s0.isFVar && c.containsFVar s0.fvarId!
            if regsDep then
              let saved ← Lean.saveState
              try closeDead gi h; dead := true
              catch _ => saved.restore
      unless dead do gs := gs.push gi
    Lean.Elab.Tactic.replaceMainGoal gs.toList

/-- `ExceptT ε M` as `(ε, M)`, if this monad is one (up to reducible unfolding, e.g. `PreSailME`).
  -/
meta def exceptTOf? (mon : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let mon ← Lean.Meta.whnfR mon
  if mon.isAppOfArity ``ExceptT 2 then return some (mon.appFn!.appArg!, mon.appArg!) else
      return none

/-- Rewrite the head of a program into plain `SailM` form, definitionally: `ExceptT.run y ↦ y`; an
`ExceptT` bind to
the inner monad's bind with `ExceptT.bindCont`; an `ExceptT` pure to `pure (.ok v)`; a lift into
`ExceptT` to
`Except.ok <$> x`; a lift of a monad into itself to `x`; `f <$> x` (non-`ExceptT`) to `x >>= fun a
=> pure (f a)`. -/
meta def expandM (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let e := e.consumeMData
  let some c := e.getAppFn.constName? | return none
  let a := e.getAppArgs
  if c == ``ExceptT.run && a.size == 4 then return some a[3]!
  if c == ``ExceptT.mk && a.size == 4 then return some a[3]!
  if c == ``Bind.bind && a.size == 6 then
    let some (ε, M) ← exceptTOf? a[0]! | return none
    let cont ← Lean.Meta.mkAppM ``ExceptT.bindCont #[a[5]!]
    let eα ← Lean.Meta.mkAppM ``Except #[ε, a[2]!]
    let eβ ← Lean.Meta.mkAppM ``Except #[ε, a[3]!]
    return some (← Lean.Meta.mkAppOptM ``Bind.bind #[M, none, eα, eβ, a[4]!, cont])
  if c == ``Pure.pure && a.size == 4 then
    let some (ε, M) ← exceptTOf? a[0]! | return none
    let ok ← Lean.Meta.mkAppOptM ``Except.ok #[ε, a[2]!, a[3]!]
    return some (← Lean.Meta.mkAppOptM ``Pure.pure #[M, none, none, ok])
  if (c == ``monadLift || c == ``liftM || c == ``MonadLiftT.monadLift || c == ``ExceptT.lift) then
    -- monadLift {m n} [inst] {α} x  /  ExceptT.lift {ε m} [Monad m] {α} x
    let x := a.back!
    let tx ← Lean.Meta.inferType x
    let tx ← Lean.Meta.whnfR tx
    let tgt ← Lean.Meta.whnfR (← Lean.Meta.inferType e)
    if tx == tgt then return some x
    let tgtM := tgt.appFn!
    let some (ε, M) ← exceptTOf? tgtM | return none
    let α := tx.appArg!
    let okF ← Lean.Meta.mkAppOptM ``Except.ok #[ε, α]
    let _ := M
    return some (← Lean.Meta.mkAppOptM ``Functor.map #[tx.appFn!, none, α, none, okF, x])
  let lastC := match c with | .str _ l => l | _ => ""
  if lastC == "throw" || lastC == "throwThe" then
    -- a throw in `ExceptT ε M β`: `pure (.error v)`, with `v` the thrown value injected into `ε` if
    -- needed
    let tgt ← Lean.Meta.whnfR (← Lean.Meta.inferType e)
    unless tgt.isApp do return none
    let some (ε, M) ← exceptTOf? tgt.appFn! | return none
    let β := tgt.appArg!
    let v := a.back!
    let tv ← Lean.Meta.inferType v
    let εr ← Lean.Meta.whnfR ε
    let inj ← if ← Lean.Meta.isDefEq tv ε then pure v
      else if εr.isAppOfArity ``Sum 2 then
        if ← Lean.Meta.isDefEq tv εr.appArg! then
          Lean.Meta.mkAppOptM ``Sum.inr #[εr.appFn!.appArg!, εr.appArg!, v]
        else if ← Lean.Meta.isDefEq tv εr.appFn!.appArg! then
          Lean.Meta.mkAppOptM ``Sum.inl #[εr.appFn!.appArg!, εr.appArg!, v]
        else return none
      else return none
    let err ← Lean.Meta.mkAppOptM ``Except.error #[ε, β, inj]
    return some (← Lean.Meta.mkAppOptM ``Pure.pure #[M, none, none, err])
  if c == ``ExceptT.bindCont || c == ``ExceptT.map_error || c == ``Function.comp then
    if let some e' ← Lean.Meta.unfoldDefinition? e then return some (← Lean.Meta.whnfCore e')
    return none
  if c == ``Functor.map && a.size == 6 then
    if (← exceptTOf? a[0]!).isSome then return none
    let M := a[0]!
    let body ← Lean.Meta.withLocalDeclD `a a[2]! fun v => do
      let r ← Lean.Meta.mkAppOptM ``Pure.pure #[M, none, a[3]!, Lean.mkApp a[4]! v]
      Lean.Meta.mkLambdaFVars #[v] r
    return some (← Lean.Meta.mkAppOptM ``Bind.bind #[M, none, a[2]!, a[3]!, a[5]!, body])
  return none

/-- Apply `expandM` to the heads of both programs, or to both bound programs of a bind. -/
meta def detExpand : Lean.Elab.Tactic.TacticM Bool := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    unless args.size == 5 do return false
    let m := args[1]!.consumeMData; let m' := args[2]!.consumeMData
    let ex (p : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
      if let some p' ← expandM p then return some p'
      if p.isAppOfArity ``Bind.bind 6 then
        if let some x' ← expandM p.getAppArgs[4]! then
            return some (Lean.mkAppN p.getAppFn (p.getAppArgs.set! 4 x'))
      return none
    let r ← ex m; let r' ← ex m'
    if r.isNone && r'.isNone then return false
    let ty' := Lean.mkAppN ty.getAppFn (args.set! 1 (r.getD m) |>.set! 2 (r'.getD m'))
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq ty']
    return true

/-- Close the goals whose hypotheses equate two different constructors (dead `match` arms after
  `split`). -/
meta def pruneCtorEq (gs : List Lean.MVarId) : Lean.MetaM (List Lean.MVarId) := do
  let env ← Lean.getEnv
  gs.filterM fun g => g.withContext do
    for d in (← Lean.getLCtx) do
      if d.isImplementationDetail then continue
      let t ← Lean.instantiateMVars d.type
      if t.isAppOfArity ``Eq 3 then
        let a := t.appFn!.appArg!; let b := t.appArg!
        match a.getAppFn.constName?, b.getAppFn.constName? with
        | some na, some nb =>
          if na != nb && (env.find? na matches some (.ctorInfo _)) && (env.find? nb matches some
              (.ctorInfo _)) then
            try
              g.contradiction
              return false
            catch _ => pure ()
        | _, _ => pure ()
    return true

/-- `split` the first match of the goal and drop the arms whose constructor equations are
  contradictory. -/
elab "det_split" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| split))
  Lean.Elab.Tactic.setGoals (← pruneCtorEq (← Lean.Elab.Tactic.getGoals))

/-- One step of `det_tac`, dispatched on the head of the left program (no speculative unification).
  -/
meta def detStepCore : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    unless ty.getAppFn.constName? == some ``DetH && args.size == 5 do
        throwError "det_step: not a DetH goal"
    let m := args[1]!.consumeMData
    let m' := args[2]!.consumeMData
    let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit :=
        Lean.Elab.Tactic.evalTactic t
    if ← detExpand then detTag.set "expand"; return
    if m.isLet || m.isMData || m.isHeadBetaTarget then
      detNorm false
      return
    let hd := m.getAppFn.constName?
    let last := headLast m
    if hd == some ``Pure.pure then
      run (← `(tactic| (refine DetH.pure ?_; first
        | det_leaf | (with_reducible rfl) | rfl | trivial | (dsimp only; rfl) | (simp; done)
        | (focus ((try dsimp only); (repeat' split) <;> (first
            | (exfalso; contradiction) | (intros; exfalso; contradiction)
            | (rename_i h; simp [h]; done) | (rename_i h1 h2; simp [h1, h2]; done)
            | (rename_i h1 h2 h3; simp [h1, h2, h3]; done) | (with_reducible rfl)
            | (dsimp only; with_reducible rfl) | (simp; done)))))))
    else if last == "throw" || last == "throwThe" then
      run (← `(tactic| exact DetH.throw))
    else if hd == some ``Functor.map then
      run (← `(tactic| refine DetH.map ?_))
    else if last == "readReg" then
      run (← `(tactic| exact DetH.readReg _))
    else if last == "assert" then
      run (← `(tactic| exact DetH.assert))
    else if hd == some ``ite then
      let a := m.getAppArgs; let a' := m'.getAppArgs
      if m'.isAppOfArity ``ite 5 && a.size == 5 && a[1]! == a'[1]! then
        applyDirect ``DetH.ite #[args[0]!, a[1]!, a[2]!, a[3]!, a'[3]!, a[4]!, a'[4]!, args[3]!,
            args[4]!] #[1, 1]
          (prune := true)
      else
        run (← `(tactic| first | det_norm | dsimp only))
    else if hd == some ``Bind.bind then
      unless m'.getAppFn.constName? == some ``Bind.bind && m.getAppNumArgs == 6 && m'.getAppNumArgs
          == 6 do
        run (← `(tactic| first | det_norm | dsimp only)); return
      let x := m.getAppArgs[4]!.consumeMData
      let x' := m'.getAppArgs[4]!.consumeMData
      let hx := x.getAppFn.constName?
      let f := m.getAppArgs[5]!
      let f' := m'.getAppArgs[5]!
      let decidedIte : Lean.Elab.Tactic.TacticM Bool := do
        let s0 := args[3]!
        unless x.isAppOfArity ``ite 5 && x == x' && s0.isFVar && x.getAppArgs[1]!.containsFVar
            s0.fvarId! do return false
        let a := x.getAppArgs
        let c := a[1]!
        if let some pf ← proveFact c then
          applyDirect ``DetH.iteBindPos #[m.getAppArgs[2]!, args[0]!, c, a[2]!, a[3]!, a[4]!, a[3]!,
              a[4]!, f, f', s0,
            args[4]!, pf] #[0]
          return true
        if let some pf ← proveFact (Lean.mkNot c) then
          applyDirect ``DetH.iteBindNeg #[m.getAppArgs[2]!, args[0]!, c, a[2]!, a[3]!, a[4]!, a[3]!,
              a[4]!, f, f', s0,
            args[4]!, pf] #[0]
          return true
        return false
      if ← decidedIte then detTag.set "decided"; return
      let evalFact ← if x == x' then findEvalFact x args[3]! else pure none
      let iteBindD : Lean.Elab.Tactic.TacticM Unit := do
        let a := x.getAppArgs; let a' := x'.getAppArgs
        if x.isAppOfArity ``ite 5 && x'.isAppOfArity ``ite 5 && a[1]! == a'[1]! then
          applyDirect ``DetH.iteBind #[m.getAppArgs[2]!, args[0]!, a[1]!, a[2]!, a[3]!, a[4]!,
              a'[3]!, a'[4]!, f, f', args[3]!,
            args[4]!] #[0]
        else run (← `(tactic| refine DetH.iteBind ?_))
      if hx == some ``Functor.map then
        run (← `(tactic| refine DetH.mapBind ?_))
      else if hx == some ``Pure.pure then
        if x'.getAppFn.constName? == some ``Pure.pure && x.getAppArgs[0]! == m.getAppArgs[0]! &&
            x'.getAppArgs[0]! == m.getAppArgs[0]! then
          applyDirect ``DetH.pureBind #[x.getAppArgs[2]!, args[0]!, x.getAppArgs[3]!,
              x'.getAppArgs[3]!, f, f', args[3]!,
            args[4]!] #[0]
        else run (← `(tactic| refine DetH.pureBind ?_))
      else if hx == some ``Bind.bind then
        if x'.getAppFn.constName? == some ``Bind.bind && x.getAppNumArgs == 6 && x'.getAppNumArgs ==
            6 &&
          x.getAppArgs[0]! == m.getAppArgs[0]! && x'.getAppArgs[0]! == m.getAppArgs[0]! then
          let b := x.getAppArgs; let b' := x'.getAppArgs
          applyDirect ``DetH.bindAssoc #[b[2]!, b[3]!, args[0]!, b[4]!, b'[4]!, b[5]!, b'[5]!, f,
              f', args[3]!, args[4]!]
            #[0]
        else run (← `(tactic| refine DetH.bindAssoc ?_))
      else if x != x' && hx == some ``ite then
        let saved ← Lean.Elab.Tactic.saveState
        try
          let α := m.getAppArgs[2]!
          let v ← Lean.Meta.mkFreshExprMVar α
          let v' ← Lean.Meta.mkFreshExprMVar α
          applyDirect ``DetH.bindVal #[α, args[0]!, x, x', f, f', args[3]!, v, v', args[4]!] #[0, 0,
              0]
          run (← `(tactic| eval_tac))
          run (← `(tactic| eval_tac))
          -- push the joins' ites into record constructors, on both sides
          let hfG ← Lean.Elab.Tactic.getMainGoal
          let hfG ← hfG.withContext do
            let vI ← Lean.instantiateMVars v
            let vI' ← Lean.instantiateMVars v'
            let r ← pushIte vI
            let r' ← pushIte vI'
            if r.isNone && r'.isNone then return hfG
            let (vp, pv) ← match r
                with | some x => pure x | none => do pure (vI, ← Lean.Meta.mkEqRefl vI)
            let (vp', pv') ← match r'
                with | some x => pure x | none => do pure (vI', ← Lean.Meta.mkEqRefl vI')
            let β := args[0]!
            let motive := Lean.mkLambda `u .default α <| Lean.mkLambda `u' .default α <|
              Lean.mkAppN (Lean.mkConst ``DetH) #[β, Lean.mkApp f (.bvar 1), Lean.mkApp f' (.bvar
                  0), args[3]!, args[4]!]
            let eqT ← Lean.Meta.mkCongr (← Lean.Meta.mkCongrArg motive pv) pv'
            let newT := Lean.mkAppN (Lean.mkConst ``DetH) #[β, Lean.mkApp f vp, Lean.mkApp f' vp',
                args[3]!, args[4]!]
            hfG.replaceTargetEq newT eqT
          Lean.Elab.Tactic.replaceMainGoal [← betaDet hfG]
          detTag.set "join"
        catch _ =>
          saved.restore (restoreInfo := false); detTag.set "push"
          iteBindD
      else if headLast x == "assert" && x == x' then
        run (← `(tactic| ((refine DetH.assertBind (fun _ => ?_)) <;>
            (first | (exfalso; contradiction)
                   | (exfalso; simp only [*, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                        Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
                        not_true_eq_false, not_false_eq_true] at *; done) | skip))))
      else if isPureDraw x then
        applyDirect ``DetH.bindAny #[m.getAppArgs[2]!, args[0]!, x, x', f, f', args[3]!, args[4]!]
            #[0, 0, 2]
        run (← `(tactic| frame_draw))
        run (← `(tactic| frame_draw))
      else if hx == some ``ite && isDrawProg x then
        detTag.set "pushdraw"; iteBindD
      else if ← Lean.Meta.isMatcherApp x then
        run (← `(tactic| first | det_split | det_norm))
      else if x == x' && headLast x == "readReg" then
        run (← `(tactic| refine DetH.bindVal (EvalTo.readReg _) (EvalTo.readReg _) ?_))
        Lean.Elab.Tactic.replaceMainGoal [← betaDet (← Lean.Elab.Tactic.getMainGoal)]
      else if evalFact.isSome then
        let some (h, v) := evalFact | throwError "unreachable"
        applyDirect ``DetH.bindVal #[m.getAppArgs[2]!, args[0]!, x, x, f, f', args[3]!, v, v,
            args[4]!, h, h] #[0]
      else if x == x' && (headLast x == "readReg" || !isModelFn x) then
        applyDirect ``DetH.bindEq #[m.getAppArgs[2]!, args[0]!, x, f, f', args[3]!, args[4]!] #[0,
            1]
      else if x == x' then
        -- a shared model call: a draw-free one is a cached `Eq` lemma; one that draws is inlined
        -- (its draws must be
        -- dead, which only the caller's context shows)
        let some c := x.getAppFn.constName? | throwError "det_step: no head"
        if ← drawFree c then
          applyDirect ``DetH.bindEq #[m.getAppArgs[2]!, args[0]!, x, f, f', args[3]!, args[4]!] #[0,
              1]
          detCached (← `(tactic| (first | det_delta | det_unfold); det_tac))
        else if !(← detFailFn.get).contains c then
          -- draws, but may still be `Eq`-deterministic standalone (dead draws behind its own
          -- asserts)
          let saved ← Lean.Elab.Tactic.saveState
          try
            applyDirect ``DetH.bindEq #[m.getAppArgs[2]!, args[0]!, x, f, f', args[3]!, args[4]!]
                #[0, 1]
            detCached (← `(tactic| (first | det_delta | det_unfold); det_tac))
            detTag.set "cachedDraw"
          catch _ =>
            saved.restore (restoreInfo := false)
            detFailFn.modify (·.insert c)
            run (← `(tactic| unfold $(Lean.mkIdent c):ident))
        else
          run (← `(tactic| unfold $(Lean.mkIdent c):ident))
      else
        run (← `(tactic| first | det_norm | (simp only [*]) | dsimp only)); detTag.set "simpfb"
    else if isPureDraw m then
      run (← `(tactic| (refine DetH.draw ?_ ?_ <;> frame_draw)))
    else
      let rEq := (args[4]!.getAppFn.constName? == some ``Eq)
      let isMatch ← Lean.Meta.isMatcherApp m
      if isMatch then
        run (← `(tactic| first | det_norm | det_split | dsimp only))
      else
        let cname := m.getAppFn.constName?.getD .anonymous
        let cached ← if rEq && m == m' && isModelFn m then
            (do pure ((← drawFree cname) || !(← detFailFn.get).contains cname)) else pure false
        let saved ← Lean.Elab.Tactic.saveState
        let ok ← if cached then
            (try detCached (← `(tactic| (first | det_delta | det_unfold); det_tac)); pure true
             catch _ => saved.restore (restoreInfo := false); detFailFn.modify (·.insert cname);
                          pure false)
          else pure false
        if ok then pure ()
        else
          run (← `(tactic| first | det_norm | det_delta | dsimp only | det_unfold))

elab_rules : tactic | `(tactic| det_step) => do
  let saved ← Lean.Elab.Tactic.saveState
  try detStepCore catch e => saved.restore (restoreInfo := false); throw e

/-- Worklist driver: run `det_step` on goals depth-first until each is closed or stuck (no
recursion). With a
fuel bound, stops after that many steps; `det_run!` also reports step / time statistics per rule
head. -/
meta def detRun (fuel : Nat) (stats : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  let mut todo := (← Lean.Elab.Tactic.getGoals)
  let mut stuck : Array Lean.MVarId := #[]
  let mut fuel := fuel
  let mut steps := 0
  let mut tbl : Std.HashMap String (Nat × Nat) := {}
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      let key ← if stats then g.withContext do
          let ty ← Lean.instantiateMVars (← g.getType)
          let a := ty.getAppArgs
          if a.size == 5 then
            let m := a[1]!.consumeMData
            let h := headLast m
            if h == "bind" && m.getAppNumArgs == 6 then
                pure s!"bind/{headLast m.getAppArgs[4]!.consumeMData}"
            else pure h
          else pure (headLast ty)
        else pure ""
      let t0 ← IO.monoMsNow
      detTag.set ""
      let saved ← Lean.Elab.Tactic.saveState
      steps := steps + 1
      try
        let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover detStepCore)
        todo := gs ++ rest
      catch e =>
        if e.isRuntime then
          if stats then
            let rows := tbl.toArray.qsort (fun a b => a.2.2 > b.2.2) |>.extract 0 25
            Lean.logInfo m!"det_run ABORT at step {steps} ({key}, \
                {(← IO.monoMsNow) - t0}ms)\n{String.intercalate "\n" (rows.toList.map fun (k, n,
                    t) => s!"{k}: {n} steps {t}ms")}"
          throw e
        saved.restore (restoreInfo := false)
        stuck := stuck.push g
        todo := rest
      if stats then
        let dt := (← IO.monoMsNow) - t0
        let tag ← detTag.get
        let key := if tag.isEmpty then key else key ++ ":" ++ tag
        let (n, t) := tbl.getD key (0, 0)
        tbl := tbl.insert key (n + 1, t + dt)
  if stats then
    let rows := tbl.toArray.qsort (fun a b => a.2.2 > b.2.2)
    let rows := rows.extract 0 25
    Lean.logInfo m!"det_run: {steps} steps, {stuck.size} stuck, {todo.length} \
        unvisited\n{String.intercalate "\n" (rows.toList.map fun (k, n, t) =>
            s!"{k}: {n} steps {t}ms")}"
  Lean.Elab.Tactic.setGoals (stuck.toList ++ todo)

syntax "det_run" (num)? : tactic
syntax "det_run!" (num)? : tactic
elab_rules : tactic
  | `(tactic| det_run $[$n]?) => detRun (n.map (·.getNat) |>.getD 200000) false
  | `(tactic| det_run! $[$n]?) => detRun (n.map (·.getNat) |>.getD 200000) true

/-- Report why `det_tac` stopped: the first remaining goal on which `det_step` fails, with its
  error. -/
elab "det_explain" : tactic => do
  let gs ← Lean.Elab.Tactic.getGoals
  if gs.isEmpty then return
  for g in gs do
    try
      let _ ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic
          (← `(tactic| det_step)))
    catch e =>
      throwError
          "det_tac stopped at{Lean.indentD (Lean.MessageData.ofGoal g)}\nbecause: {e.toMessageData}"
  throwError "det_tac: {gs.length} goals remain, det_step still applies to each (repeat' limit?); \
      first:{Lean.indentD (Lean.MessageData.ofGoal gs[0]!)}"

/-- Lockstep two-run execution. -/
macro_rules | `(tactic| det_tac) => `(tactic| (det_run; det_explain))

end IsaWitness.Std.Translate.Proof
