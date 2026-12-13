/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import ArmFull
public import Lean
public meta import Lean

public section

-- CORE: proof-producing search for "this action never ends in an architectural (`.User`)
-- exception". Shape follows IsaWitness.Std.Kit.Tools.NoReturn (join points, constructor cases,
-- model unfolding); the bind rule needs both sides, throws must be non-`.User`, and primitive
-- leaves close by a fixed tactic. Every emitted theorem is checked by the kernel; unknown forms
-- refuse.

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

namespace IsaWitness.Std.Kit.Tools.NoUser
set_option autoImplicit false

theorem nu_bind {P : ArmFull.exception → Prop} {σ α β : Type}
    (x : EStateM (Sail.Error ArmFull.exception) σ α)
    (f : α → EStateM (Sail.Error ArmFull.exception) σ β)
    (hx : NoUserBut P x) (hf : ∀ a, NoUserBut P (f a)) : NoUserBut P (EStateM.bind x f) := by
  intro s e t h
  cases hxs : x s with
  | ok a u =>
    simp only [EStateM.bind, hxs] at h
    exact hf a u e t h
  | error e' u =>
    simp only [EStateM.bind, hxs] at h
    injection h with h1 h2
    subst h1; subst h2
    exact hx s e u hxs

theorem nu_ite {P : ArmFull.exception → Prop} {σ α : Type} (p : Prop) (dec : Decidable p)
    (yes no : EStateM (Sail.Error ArmFull.exception) σ α) (hy : NoUserBut P yes)
        (hn : NoUserBut P no) :
    NoUserBut P (@ite _ p dec yes no) := by
  cases dec with
  | isTrue h => simpa only [if_pos h] using hy
  | isFalse h => simpa only [if_neg h] using hn

theorem nu_dite {P : ArmFull.exception → Prop} {σ α : Type} (p : Prop) (dec : Decidable p)
    (yes : p → EStateM (Sail.Error ArmFull.exception) σ α)
        (no : ¬ p → EStateM (Sail.Error ArmFull.exception) σ α)
    (hy : ∀ h, NoUserBut P (yes h)) (hn : ∀ h, NoUserBut P (no h)) :
    NoUserBut P (@dite _ p dec yes no) := by
  cases dec with
  | isTrue h => simpa only [dif_pos h] using hy h
  | isFalse h => simpa only [dif_neg h] using hn h

theorem nu_throw {P : ArmFull.exception → Prop} {σ α : Type} (err : Sail.Error ArmFull.exception)
    (h : ∀ u, err = .User u → P u) :
    NoUserBut P (EStateM.throw err : EStateM (Sail.Error ArmFull.exception) σ α) := by
  intro s e t hh
  simp only [EStateM.throw] at hh
  injection hh with h1 _
  exact h e h1

theorem nu_ok {P : ArmFull.exception → Prop} {σ α : Type}
    (x : EStateM (Sail.Error ArmFull.exception) σ α)
    (h : ∀ s, ∃ a t, x s = .ok a t) : NoUserBut P x := by
  intro s e t hh
  obtain ⟨a, u, hx⟩ := h s
  rw [hx] at hh
  cases hh

theorem nu_pure {P : ArmFull.exception → Prop} {σ α : Type} (a : α) : NoUserBut P
    (pure a : EStateM (Sail.Error ArmFull.exception) σ α) :=
  nu_ok _ (fun s => ⟨a, s, rfl⟩)

theorem nu_except_bind {P : ArmFull.exception → Prop} {σ ε' α β : Type}
    (x : ExceptT ε' (EStateM (Sail.Error ArmFull.exception) σ) α)
    (f : α → ExceptT ε' (EStateM (Sail.Error ArmFull.exception) σ) β)
    (hx : NoUserBut P (σ := σ) (α := Except ε' α) x)
                                       (hf : ∀ a, NoUserBut P (σ := σ) (α := Except ε' β) (f a)) :
    NoUserBut P (σ := σ) (α := Except ε' β) (ExceptT.bind x f) := by
  intro s e t h
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind] at h
  cases hxs : x s with
  | ok r u =>
    rw [hxs] at h
    cases r with
    | ok a => exact hf a u e t h
    | error err => simp [pure, EStateM.pure] at h
  | error e' u =>
    rw [hxs] at h
    injection h with h1 h2
    subst h1; subst h2
    exact hx s e u hxs

theorem nu_map {P : ArmFull.exception → Prop} {σ α β : Type} (g : α → β)
    (x : EStateM (Sail.Error ArmFull.exception) σ α) (hx : NoUserBut P x) :
    NoUserBut P (EStateM.map g x) := by
  intro s e t h
  cases hxs : x s with
  | ok a u => simp [EStateM.map, hxs] at h
  | error e' u =>
    simp only [EStateM.map, hxs] at h
    injection h with h1 h2
    subst h1; subst h2
    exact hx s e u hxs

theorem nu_except_lift {P : ArmFull.exception → Prop} {σ ε' α : Type}
    (x : EStateM (Sail.Error ArmFull.exception) σ α) (hx : NoUserBut P x) :
    NoUserBut P (σ := σ) (α := Except ε' α) (ExceptT.lift x : ExceptT ε'
                                 (EStateM (Sail.Error ArmFull.exception) σ) α) := by
  intro s e t h
  simp only [ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map] at h
  cases hxs : x s with
  | ok a u => rw [hxs] at h; cases h
  | error e' u =>
    rw [hxs] at h
    injection h with h1 h2
    subst h1; subst h2
    exact hx s e u hxs

theorem nu_int_range_loop {P : ArmFull.exception → Prop} {σ β : Type} (range : IntRange)
    (body : (index : Int) → index ∈ range → β → EStateM (Sail.Error ArmFull.exception) σ
        (ForInStep β))
    (bodyFrame : ∀ index member value, NoUserBut P (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    NoUserBut P (IntRange.forIn'.loop range body value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    apply nu_bind (body index member value) _ (bodyFrame index member value)
    intro step
    cases step with
    | done value => exact nu_pure value
    | yield value => exact ih value
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact nu_pure value

theorem nu_int_range_loop_except {P : ArmFull.exception → Prop} {σ ε' β : Type} (range : IntRange)
    (body : (index : Int) → index ∈ range → β → ExceptT ε'
        (EStateM (Sail.Error ArmFull.exception) σ) (ForInStep β))
    (bodyFrame : ∀ index member value, NoUserBut P
        (σ := σ) (α := Except ε' (ForInStep β)) (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    NoUserBut P (σ := σ) (α := Except ε' β)
      (IntRange.forIn'.loop (m := ExceptT ε' (EStateM (Sail.Error ArmFull.exception) σ)) range body
                                    value index aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    apply nu_except_bind (body index member value) _ (bodyFrame index member value)
    intro step
    cases step with
    | done value => exact nu_pure (Except.ok value)
    | yield value => exact ih value
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact nu_pure (Except.ok value)


theorem e_bind {P : ArmFull.exception → Prop} {σ γ α β : Type} (x : ExceptT (EE γ) (EM σ) α)
    (f : α → ExceptT (EE γ) (EM σ) β)
    (hx : NoUserEBut P x) (hf : ∀ a, NoUserEBut P (f a)) : NoUserEBut P (ExceptT.bind x f) := by
  constructor
  · intro s e t h
    simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind] at h
    cases hxs : x s with
    | ok r u =>
      rw [hxs] at h
      cases r with
      | ok a => exact (hf a).1 u e t h
      | error err => simp [pure, EStateM.pure] at h
    | error e' u =>
      rw [hxs] at h
      injection h with h1 h2
      subst h1; subst h2
      exact hx.1 s e u hxs
  · intro s e t h
    simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind] at h
    cases hxs : x s with
    | ok r u =>
      rw [hxs] at h
      cases r with
      | ok a => exact (hf a).2 u e t h
      | error err =>
        simp only [pure, EStateM.pure] at h
        injection h with h1 h2
        subst h2
        injection h1 with h3
        subst h3
        exact hx.2 s e u hxs
    | error e' u => rw [hxs] at h; cases h

theorem e_lift {P : ArmFull.exception → Prop} {σ γ α : Type} (x : EM σ α) (hx : NoUserBut P x) :
    NoUserEBut P (ExceptT.lift x : ExceptT (EE γ) (EM σ) α) := by
  constructor
  · exact nu_except_lift x hx
  · intro s e t h
    simp only [ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map] at h
    cases hxs : x s with
    | ok a u => rw [hxs] at h; cases h
    | error e' u => rw [hxs] at h; cases h

theorem e_ite {P : ArmFull.exception → Prop} {σ γ β : Type} (p : Prop) (dec : Decidable p)
    (yes no : ExceptT (EE γ) (EM σ) β)
    (hy : NoUserEBut P yes) (hn : NoUserEBut P no) : NoUserEBut P (@ite _ p dec yes no) := by
  cases dec with
  | isTrue h => simpa only [if_pos h] using hy
  | isFalse h => simpa only [if_neg h] using hn

theorem e_dite {P : ArmFull.exception → Prop} {σ γ β : Type} (p : Prop) (dec : Decidable p)
    (yes : p → ExceptT (EE γ) (EM σ) β) (no : ¬ p → ExceptT (EE γ) (EM σ) β)
    (hy : ∀ h, NoUserEBut P (yes h)) (hn : ∀ h, NoUserEBut P (no h)) : NoUserEBut P
        (@dite _ p dec yes no) := by
  cases dec with
  | isTrue h => simpa only [dif_pos h] using hy h
  | isFalse h => simpa only [dif_neg h] using hn h

theorem e_pure {P : ArmFull.exception → Prop} {σ γ β : Type} (b : β) : NoUserEBut P
    (pure b : ExceptT (EE γ) (EM σ) β) :=
  ⟨nu_ok _ (fun s => ⟨_, s, rfl⟩), fun s e t h => by cases h⟩

theorem e_int_range_loop {P : ArmFull.exception → Prop} {σ γ β : Type} (range : IntRange)
    (body : (index : Int) → index ∈ range → β → ExceptT (EE γ) (EM σ) (ForInStep β))
    (bodyFrame : ∀ index member value, NoUserEBut P (body index member value))
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    NoUserEBut P (IntRange.forIn'.loop (m := ExceptT (EE γ) (EM σ)) range body value index
                                               aligned) := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left member]
    apply e_bind (body index member value) _ (bodyFrame index member value)
    intro step
    cases step with
    | done value => exact e_pure value
    | yield value => exact ih value
  | case2 value index aligned outside =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right outside]
    exact e_pure value

theorem e_map {P : ArmFull.exception → Prop} {σ γ α β : Type} (g : α → β)
    (x : ExceptT (EE γ) (EM σ) α) (hx : NoUserEBut P x) :
    NoUserEBut P (ExceptT.map g x) := by
  constructor
  · intro s e t h
    simp only [ExceptT.map, ExceptT.mk, bind, EStateM.bind] at h
    cases hxs : x s with
    | ok r u =>
      rw [hxs] at h
      cases r <;> simp [pure, EStateM.pure] at h
    | error e' u =>
      rw [hxs] at h
      injection h with h1 h2
      subst h1; subst h2
      exact hx.1 s e u hxs
  · intro s e t h
    simp only [ExceptT.map, ExceptT.mk, bind, EStateM.bind] at h
    cases hxs : x s with
    | ok r u =>
      rw [hxs] at h
      cases r with
      | ok a => simp [pure, EStateM.pure] at h
      | error err =>
        simp only [pure, EStateM.pure] at h
        injection h with h1 h2
        subst h2
        injection h1 with h3
        subst h3
        exact hx.2 s e u hxs
    | error e' u => rw [hxs] at h; cases h

universe u in
theorem nu_eqrec_const {P : ArmFull.exception → Prop} {σ α : Type} {β : Sort u} {a b : β}
    (h : a = b)
    (m : EStateM (Sail.Error ArmFull.exception) σ α) (hm : NoUserBut P m) :
    NoUserBut P (@Eq.rec β a (fun _ _ => EStateM (Sail.Error ArmFull.exception) σ α) m b h) := by
  subst h; exact hm

universe u in
theorem e_eqrec_const {P : ArmFull.exception → Prop} {σ γ α : Type} {β : Sort u} {a b : β}
    (h : a = b)
    (m : ExceptT (EE γ) (EM σ) α) (hm : NoUserEBut P m) :
    NoUserEBut P (@Eq.rec β a (fun _ _ => ExceptT (EE γ) (EM σ) α) m b h) := by
  subst h; exact hm

theorem nu_while {P : ArmFull.exception → Prop} {α : Type} (fuel : Nat) (cond : α → SailM Bool)
    (init : α) (body : α → SailM α)
    (hc : ∀ v, NoUserBut P (cond v)) (hb : ∀ v, NoUserBut P (body v)) :
    NoUserBut P (ArmFull.sailWhileFuelM fuel cond init body : SailM α) := by
  induction fuel generalizing init with
  | zero => intro s e t h; cases h
  | succ n ih =>
    simp only [ArmFull.sailWhileFuelM]
    apply nu_bind _ _ (hc init)
    intro b
    cases b
    · exact nu_pure init
    · exact nu_bind _ _ (hb init) (fun v => ih v)

theorem nu_until {P : ArmFull.exception → Prop} {α : Type} (fuel : Nat) (cond : α → SailM Bool)
    (init : α) (body : α → SailM α)
    (hc : ∀ v, NoUserBut P (cond v)) (hb : ∀ v, NoUserBut P (body v)) :
    NoUserBut P (ArmFull.sailUntilFuelM fuel cond init body : SailM α) := by
  induction fuel generalizing init with
  | zero => intro s e t h; cases h
  | succ n ih =>
    simp only [ArmFull.sailUntilFuelM]
    apply nu_bind _ _ (hb init)
    intro x
    apply nu_bind _ _ (hc x)
    intro b
    cases b
    · exact ih x
    · exact nu_pure x

theorem e_while {P : ArmFull.exception → Prop} {ρ α : Type} (fuel : Nat) (cond : α → SailME ρ Bool)
    (init : α) (body : α → SailME ρ α)
    (hc : ∀ v, NoUserEBut P (cond v)) (hb : ∀ v, NoUserEBut P (body v)) :
    NoUserEBut P (ArmFull.sailWhileFuelM fuel cond init body : SailME ρ α) := by
  induction fuel generalizing init with
  | zero => constructor <;> (intro s e t h; cases h)
  | succ n ih =>
    simp only [ArmFull.sailWhileFuelM]
    apply e_bind _ _ (hc init)
    intro b
    cases b
    · exact e_pure init
    · exact e_bind _ _ (hb init) (fun v => ih v)

theorem e_until {P : ArmFull.exception → Prop} {ρ α : Type} (fuel : Nat) (cond : α → SailME ρ Bool)
    (init : α) (body : α → SailME ρ α)
    (hc : ∀ v, NoUserEBut P (cond v)) (hb : ∀ v, NoUserEBut P (body v)) :
    NoUserEBut P (ArmFull.sailUntilFuelM fuel cond init body : SailME ρ α) := by
  induction fuel generalizing init with
  | zero => constructor <;> (intro s e t h; cases h)
  | succ n ih =>
    simp only [ArmFull.sailUntilFuelM]
    apply e_bind _ _ (hb init)
    intro x
    apply e_bind _ _ (hc x)
    intro b
    cases b
    · exact ih x
    · exact e_pure x

theorem e_run {P : ArmFull.exception → Prop} {α : Type} (m : ArmFull.SailME α α)
    (hm : NoUserEBut P m) : NoUserBut P (ArmFull.SailME.run m) := by
  intro s e t h
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, bind, EStateM.bind, ExceptT.run] at h
  cases hms : m s with
  | ok r u =>
    rw [hms] at h
    cases r with
    | ok v => simp [pure, EStateM.pure] at h
    | error x =>
      cases x with
      | inr v => simp [pure, EStateM.pure] at h
      | inl err =>
        have h' : (EStateM.Result.error err u : EStateM.Result (Sail.Error ArmFull.exception) _ α) =
            .error (.User e) t := h
        injection h' with h1 h2
        subst h1; subst h2
        exact hm.2 s e u hms
  | error e' u =>
    rw [hms] at h
    injection h with h1 h2
    subst h1; subst h2
    exact hm.1 s e u hms

open Lean Meta Elab Term Command

/-- A leaf that always ends `ok`: `nu_ok` with the result computed (`whnfD`), closed by `rfl`; no
tactic syntax. -/
meta def okLeaf (pred action : Expr) : TermElabM (Option Expr) := do
  if ← isE action then return none
  let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
  let saved ← saveState
  try
    let gs ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels ``nu_ok)
    let gs ← gs.filterM fun g => return !(← g.isAssigned)
    let [g] := gs | throwError "nu_ok shape"
    let (s, g) ← g.intro1P
    g.withContext do
      let r ← whnfD (mkApp action (mkFVar s))
      unless r.isAppOfArity ``EStateM.Result.ok 5 do throwError "not ok"
      let g ← g.existsIntro (r.getArg! 3)
      let g ← g.existsIntro (r.getArg! 4)
      g.refl
    let pf ← instantiateMVars goal
    if pf.hasMVar then throwError "open"
    return some pf
  catch _ =>
    saved.restore
    return none

/-- The fixed leaf tactic. -/
meta def leafProof (target : Expr) : TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let tac ← if target.isAppOf ``NoUserEBut then
        `(tactic| (constructor; (first
              | (apply IsaWitness.Std.Kit.Tools.NoUser.nu_ok; intro s; exact ⟨_, _, rfl⟩)
              | (intro s e t h; cases h)); (intro s e t h; cases h)))
      else
        `(tactic| first
          | (apply IsaWitness.Std.Kit.Tools.NoUser.nu_ok; intro s; exact ⟨_, _, rfl⟩)
          | (intro s e t h; cases h))
    let remaining ← Term.withoutErrToSorry (Lean.Elab.Tactic.run goal.mvarId!
                      (Lean.Elab.Tactic.evalTactic tac))
    unless remaining.isEmpty do throwError "leaf goals remain"
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry then throwError "leaf incomplete"
    return some proof
  catch _ =>
    saved.restore
    return none

meta partial def proveCore (cache : IO.Ref (Std.HashMap Name Name)) (stem : Name) (pred : Expr)
               (action : Expr)
    (known : Array (Expr × Expr)) (depth : Nat := 0) : TermElabM Expr := do
  if depth > 3000
      then throwError "no-user: structural budget at {action.getAppFn.constName?}: \
          {(← ppExpr action).pretty.take 600}"
  let action := action.consumeMData.headBeta
  if let .letE name type value body _ := action then
    if value.isLambda && name.toString.startsWith "__do_jp" then
      return ← withLetDecl name type value fun jp => do
        let .lam binder domain rest info := value | throwError "joinpoint shape"
        let universal ← withLocalDecl binder info domain fun argument => do
          let proof ← proveCore cache stem pred (rest.instantiate1 argument) known (depth+1)
          mkLambdaFVars #[argument] proof
        let proposition ← inferType universal
        withLetDecl `noUserContinuation proposition universal fun evidence => do
          let result ← proveCore cache stem pred (body.instantiate1 jp) (known.push (jp,evidence))
                         (depth+1)
          mkLetFVars #[jp,evidence] result
    else
      return ← proveCore cache stem pred (body.instantiate1 value) known (depth+1)
  let head := action.getAppFn
  let args := action.getAppArgs
  for (jp,evidence) in known do
    if head == jp then
      return mkAppN evidence args
  let e ← isE action
  -- direct leaves (no tactic syntax): `pure` by `nu_pure`/`e_pure`, applied natively to the judged
  -- type
  if head.isConstOf ``Pure.pure && args.size == 4 then
    let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
    let saved ← saveState
    try
      let gs ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels (if e then ``e_pure else ``nu_pure))
      if (← gs.allM fun g => g.isAssigned) then
        let pf ← instantiateMVars goal
        unless pf.hasMVar do return pf
      saved.restore
    catch _ => saved.restore
  -- `liftM`/`monadLift` into an early-return block: the `ExceptT.lift` law (the kernel unfolds the
  -- lift)
  if e && (head.isConstOf ``liftM || head.isConstOf ``MonadLiftT.monadLift || head.isConstOf
      ``MonadLift.monadLift) && args.size >= 1 then
    let x := args.back!
    let saved ← saveState
    try
      let hx ← proveCore cache stem pred x known (depth+1)
      let .app (.app (.app (.const ``ExceptT _) ε') _) _ ← whnfR (← inferType action) |
        throwError "no-user: lift type shape"
      let γ := ε'.getAppArgs.back!
      return ← checkLaw pred (← mkAppOptM ``e_lift #[none, none, some γ, none, some x, some hx])
                                  action "liftM"
    catch _ => saved.restore
  -- early-return block run
  if head.isConstOf ``ArmFull.SailME.run && args.size == 2 then
    let m := args[1]!
    let hm ← proveCore cache stem pred m known (depth+1)
    return ← checkLaw pred (← mkAppM ``e_run #[m, hm]) action "run"
  if head.isConstOf ``EStateM.throw && args.size == 4 then
    let err := args[3]!
    let hyp ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `u (mkConst ``ArmFull.exception)
                                                  fun u => do
        mkForallFVars #[u] (← mkArrow (← mkEq err (← mkAppM ``Sail.Error.User #[u]))
                                                       (← whnfR (mkApp pred u))))
    -- a non-`.User` throw closes by `cases`; an allowed `.User` throw leaves `P e`, closed by
    -- evaluation
    let tac ← `(tactic| (intro u h; cases h <;> first | rfl | trivial | decide | simp))
    let remaining ← try Term.withoutErrToSorry (Lean.Elab.Tactic.run hyp.mvarId!
                      (Lean.Elab.Tactic.evalTactic tac))
      catch _ => throwError "no-user: throw of a possibly architectural exception outside the \
          allowed set: {← ppExpr err}"
    unless remaining.isEmpty
        do throwError "no-user: throw of a possibly architectural exception: {← ppExpr err}"
    if (← instantiateMVars hyp).hasSorry
            then throwError "no-user: throw evidence incomplete: {← ppExpr err}"
    return ← mkAppOptM ``nu_throw #[some pred, some args[1]!, some args[2]!, some err, some
               (← instantiateMVars hyp)]
  if (head.isConstOf ``Bind.bind && args.size == 6) ||
      (head.isConstOf ``EStateM.bind && args.size == 6) ||
      (head.isConstOf ``ExceptT.bind && args.size == 7) then
    let first := args[args.size-2]!
    let next := args.back!
    let hx ← proveCore cache stem pred first known (depth+1)
    let .forallE binder domain _ info ← whnf (← inferType next) |
      throwError "no-user: missing bind continuation"
    let hf ← withLocalDecl binder info domain fun value => do
      mkLambdaFVars #[value] (← proveCore cache stem pred (mkApp next value) known (depth+1))
    let law := if e then ``e_bind else ``nu_bind
    return ← checkLaw pred (← mkAppM law #[first, next, hx, hf]) action "bind"
  if head.isConstOf ``IntRange.forIn'.loop && args.size >= 5 then
    let range := args[args.size-5]!
    let body := args[args.size-4]!
    let value := args[args.size-3]!
    let index := args[args.size-2]!
    let aligned := args.back!
    let bodyFrame ← forallTelescope (← inferType body) fun parameters _ => do
      unless parameters.size == 3 do throwError "no-user: integer range body has unexpected binders"
      mkLambdaFVars parameters (← proveCore cache stem pred (mkAppN body parameters) known
                                    (depth+1))
    let law := if e then ``e_int_range_loop else ``nu_int_range_loop
    return ← checkLaw pred (← mkAppM law #[range, body, bodyFrame, value, index, aligned]) action
                                "loop"
  if e && head.isConstOf ``ExceptT.lift && args.size >= 1 then
    let x := args.back!
    let hx ← proveCore cache stem pred x known (depth+1)
    let .app (.app (.app (.const ``ExceptT _) ε') _) _ ← whnfR (← inferType action) |
      throwError "no-user: lift type shape"
    let γ := ε'.getAppArgs.back!
    return ← checkLaw pred (← mkAppOptM ``e_lift #[none, none, some γ, none, some x, some hx])
                                action "lift"
  if e && ((head.isConstOf ``Functor.map && args.size == 6) ||
      (head.isConstOf ``ExceptT.map && args.size == 7)) then
    let g := args[args.size-2]!
    let x := args.back!
    let hx ← proveCore cache stem pred x known (depth+1)
    return ← checkLaw pred (← mkAppM ``e_map #[g, x, hx]) action "map"
  if !e && ((head.isConstOf ``Functor.map && args.size == 6) ||
      (head.isConstOf ``EStateM.map && args.size == 6)) then
    let g := args[4]!
    let x := args[5]!
    let saved ← saveState
    try
      let hx ← proveCore cache stem pred x known (depth+1)
      return ← checkLaw pred (← mkAppM ``nu_map #[g, x, hx]) action "map"
    catch _ => saved.restore
  if head.isConstOf ``Eq.rec && args.size == 6 then
    let motive := args[2]!
    let constant ← forallBoundedTelescope (← inferType motive) (some 2) fun xs _ => do
      if xs.size != 2 then return false
      let body ← whnfR (mkAppN motive xs).headBeta
      return !(body.containsFVar xs[0]!.fvarId! || body.containsFVar xs[1]!.fvarId!)
    if constant then
      let m := args[3]!
      let hm ← proveCore cache stem pred m known (depth+1)
      let law := if e then ``e_eqrec_const else ``nu_eqrec_const
      return ← checkLaw pred (← mkAppM law #[args[5]!, m, hm]) action "cast"
  if (head.isConstOf ``ArmFull.sailWhileFuelM || head.isConstOf ``ArmFull.sailUntilFuelM) &&
      args.size >= 4 then
    let fuel := args[args.size-4]!
    let cond := args[args.size-3]!
    let init := args[args.size-2]!
    let body := args.back!
    let fnProof (f : Expr) : TermElabM Expr := do
      let .forallE n d _ bi
          ← whnf (← inferType f) | throwError "no-user: loop callback is not a function"
      withLocalDecl n bi d fun v => do mkLambdaFVars #[v]
                                         (← proveCore cache stem pred (mkApp f v) known (depth+1))
    let hc ← fnProof cond
    let hb ← fnProof body
    let isWhile := head.isConstOf ``ArmFull.sailWhileFuelM
    let law := if e then (if isWhile then ``e_while else ``e_until)
      else (if isWhile then ``nu_while else ``nu_until)
    return ← checkLaw pred (← mkAppM law #[fuel, cond, init, body, hc, hb]) action "fuel loop"
  if head.isConstOf ``ite && args.size == 5 then
    let yes ← proveCore cache stem pred args[3]! known (depth+1)
    let no ← proveCore cache stem pred args[4]! known (depth+1)
    let law := if e then ``e_ite else ``nu_ite
    return ← checkLaw pred (← mkAppM law #[args[1]!, args[2]!, args[3]!, args[4]!, yes, no]) action
                                "ite"
  if head.isConstOf ``dite && args.size == 5 then
    let p := args[1]!
    let yes ← withLocalDeclD `h p fun h => do
      mkLambdaFVars #[h] (← proveCore cache stem pred (mkApp args[3]! h) known (depth+1))
    let no ← withLocalDeclD `h (mkNot p) fun h => do
      mkLambdaFVars #[h] (← proveCore cache stem pred (mkApp args[4]! h) known (depth+1))
    let law := if e then ``e_dite else ``nu_dite
    return ← checkLaw pred (← mkAppM law #[p, args[2]!, args[3]!, args[4]!, yes, no]) action "dite"
  if let .const recursor _ := head then
    if let .recInfo info ← getConstInfo recursor then
      let reduced ← whnfCore action
      if reduced != action then return ← mkExpectedTypeHint
                                           (← proveCore cache stem pred reduced known (depth+1))
                                                (← judgeType pred action)
      let some major := args[info.getMajorIdx]? | throwError "case: missing major"
      unless major.isFVar do
        -- Name the scrutinee, then case on the new variable.
        let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
        let (_, g) ← goal.mvarId!.generalize #[{ expr := major, xName? := some `scrutinee }]
        g.withContext do
          let target ← instantiateMVars (← g.getType)
          unless target.isAppOf ``NoUserBut || target.isAppOf ``NoUserEBut
              do throwError "case: generalize changed the target"
          let proof ← proveCore cache stem pred target.getAppArgs.back! known (depth+1)
          g.assign proof
        let result ← instantiateMVars goal
        if result.hasMVar || result.hasSorry
            then throwError "case: incomplete proof after generalize"
        return result
      let majorType ← whnf (← inferType major)
      let .const typeName _ := majorType.getAppFn | throwError "case: unknown data type"
      let .inductInfo data ← getConstInfo typeName | throwError "case: not data"
      if typeName != ``Eq && (data.isRec || data.numIndices != 0 || data.ctors.length > 256) then
        throwError "case: recursive/indexed/large data refused: {typeName} rec={data.isRec} \
            idx={data.numIndices} ctors={data.ctors.length}"
      let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
      for branch in ← goal.mvarId!.cases major.fvarId! do
        branch.mvarId.withContext do
          let target ← instantiateMVars (← branch.mvarId.getType)
          unless target.isAppOf ``NoUserBut || target.isAppOf ``NoUserEBut
              do throwError "case: target changed"
          let mapped := known.map fun (jp,proof) => (branch.subst.apply jp, branch.subst.apply
                                                       proof)
          let proof ← proveCore cache stem pred target.getAppArgs.back! mapped (depth+1)
          branch.mvarId.assign proof
      let result ← instantiateMVars goal
      if result.hasMVar || result.hasSorry then throwError "case: incomplete proof"
      return result
  if let .const name levels := head then
    if (`ArmFull.Functions).isPrefixOf name || (`IsaWitness.Std).isPrefixOf name ||
        (← Lean.Meta.isMatcher name) then
      if let .defnInfo definition ← getConstInfo name then
        -- A model function applied to all its parameters: prove `∀ params, J (F params)` once,
        -- reuse it.
        if (`ArmFull.Functions).isPrefixOf name && levels.isEmpty &&
            !(← Lean.Meta.isMatcher name) then
          if let some aux := (← cache.get)[name]? then
            let proof := mkAppN (mkConst aux) args
            if ← withTransparency .reducible <| isDefEq (← inferType proof)
                                                             (← judgeType pred action) then
              return proof
          else
            let generic? ← forallBoundedTelescope definition.type args.size fun params _ => do
              unless params.size == args.size do return none
              let call := mkAppN (mkConst name) params
              if !(← isType call) && (← isProp (← judgeType pred call)) then
                let value := definition.value.instantiateLevelParams definition.levelParams levels
                trace[isawitness.nouser] "prove {depth} {name}"
                let proof ← mkExpectedTypeHint (← proveCore cache stem pred
                                                    (mkAppN value params).headBeta #[] (depth+1))
                  (← judgeType pred call)
                let proof ← instantiateMVars proof
                let type ← mkForallFVars params (← judgeType pred call)
                let value ← mkLambdaFVars params proof
                if value.hasMVar || value.hasFVar || value.hasSorry then return none
                let aux := stem ++ (`_nu).append name
                addDecl (.thmDecl {name := aux, levelParams := [], type, value})
                cache.modify (·.insert name aux)
                return some aux
              else return none
            if let some aux := generic? then
              let proof := mkAppN (mkConst aux) args
              return ← mkExpectedTypeHint proof (← judgeType pred action)
        let value := definition.value.instantiateLevelParams definition.levelParams levels
        return ← mkExpectedTypeHint (← proveCore cache stem pred (mkAppN value args).headBeta known
                                         (depth+1)) (← judgeType pred action)
  if let some proof ← okLeaf pred action then return proof
  -- an `assert` is never closed by the leaf tactic (its condition is a parameter): unfold it
  -- directly
  unless head.isConstOf ``ArmFull.assert || head.isConstOf
      ``Sail.ConcurrencyInterfaceV1.PreSail.assert do
    if let some proof ← leafProof (← judgeType pred action) then return proof
  if let some unfolded ← unfoldDefinition? action then
    if unfolded != action then
      return ← mkExpectedTypeHint (← proveCore cache stem pred unfolded known (depth+1))
                                       (← judgeType pred action)
  let reduced ← whnfCore action
  if reduced != action then return ← mkExpectedTypeHint (← proveCore cache stem pred reduced known
                                                             (depth+1)) (← judgeType pred action)
  throwError "no-user: unsupported head {head.constName?} (early-return block: {e}); action \
      {← ppExpr action}"

meta def elaborateInput (name input : Syntax) (allowing : Option Syntax) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let input ← elabTerm input none
    synthesizeSyntheticMVarsNoPostponing
    let input ← instantiateMVars input
    if input.hasMVar then throwError "no-user: unresolved input"
    let predTy ← mkArrow (mkConst ``ArmFull.exception) (mkSort .zero)
    let pred ← match allowing with
      | some stx => do
        let p ← elabTermEnsuringType stx predTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      | none => withLocalDeclD `u (mkConst ``ArmFull.exception)
                  fun u => mkLambdaFVars #[u] (mkConst ``False)
    if pred.hasMVar then throwError "no-user: unresolved allowed-exception predicate"
    lambdaTelescope input fun args action => do
      let root := action.getAppFn.constName?.getD .anonymous
      unless (`ArmFull.Functions).isPrefixOf root || (`IsaWitness.Std).isPrefixOf root do
        throwError "no-user: expected a model action or a standard-library definition"
      let expected ← if allowing.isSome then judgeType pred action
        else if ← isE action then mkAppM ``NoUserE #[action] else mkAppM ``NoUser #[action]
      let cache ← IO.mkRef ({} : Std.HashMap Name Name)
      let proof ← proveCore cache name pred action #[]
      let proof ← instantiateMVars proof
      unless ← withTransparency .all (isDefEq (← inferType proof) expected) do
        throwError "no-user: requested action changed"
      let type ← mkForallFVars args expected
      let value ← mkLambdaFVars args proof
      if value.hasMVar || value.hasSorry || value.hasFVar then
        throwError "no-user: incomplete or unclosed proof"
      withTransparency .all (check type)
      addDecl (.thmDecl {name, levelParams := [], type, value})
      logInfo m!"no-user {name}: checked requested action; no premise supplied"

syntax (name := exceptionNoUserCmd) "exception_no_user " ident " : " term (" allowing " term)? :
                  command
@[command_elab exceptionNoUserCmd]
meta def elaborateNoUser : CommandElab := fun stx => do
  match stx with
  | `(exception_no_user $name:ident : $input:term allowing $p:term)
      => elaborateInput name input (some p)
  | `(exception_no_user $name:ident : $input:term) => elaborateInput name input none
  | _ => throwUnsupportedSyntax

/-- `source_no_user name : fun args => f args` proves `∀ args, NoUser (f args)` (or `NoUserE` for an
early-return block) by walking the actual source; same elaborator as `exception_no_user`. -/
macro "source_no_user " name:ident " : " input:term : command => `(exception_no_user $name : $input)
/-- `source_no_user name : fun args => f args allowing P` proves `∀ args, NoUserBut P (f args)`:
every `.User`
exception a run ends in satisfies `P` (each allowed throw is checked by evaluating `P` at its
exception). -/
macro "source_no_user " name:ident " : " input:term &" allowing " p:term : command =>
  `(exception_no_user $name : $input allowing $p)

end IsaWitness.Std.Kit.Tools.NoUser
