module
public import ArmFull
public meta import Lean
public section
/-!
# ModelIface G: generic program-step tactics (private)

Head tests, `match`/`casesOn` splits, unfolding of a called model function, beta, join points and
local
hypotheses, for goals of the form `P p` or `P (ExceptT.run p)`. Ported from the v9 closure kit
(`Kit.Closure.Core`); keyed on program constructs only, never on a specification function.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option Elab.async false
namespace IsaWitness.ModelIface.Summary
set_option autoImplicit false

/-! ## Tactics -/

/-- Tree size of `e`, counting at most `cap` nodes (a shared DAG can be exponentially larger as a
tree). -/
meta partial def sizeUpTo (cap : Nat) (e : Lean.Expr) : Nat :=
  go e 0
where
  go (e : Lean.Expr) (n : Nat) : Nat :=
    if n ≥ cap then n else
    match e with
    | .app f a => go a (go f (n + 1))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t (n + 1))
    | .letE _ t v b _ => go b (go v (go t (n + 1)))
    | .mdata _ b | .proj _ _ b => go b (n + 1)
    | _ => n + 1

open Lean Elab Tactic Meta in
/-- The program `p` of a goal `P p` or `P (ExceptT.run p)`, and the goal's parts. -/
meta def goalProgram (t : Expr) : MetaM (Expr × Expr × Bool) := do
  let some p0 := t.getAppArgs.back? | throwError "not a program property"
  let isRun := p0.getAppFn.constName? == some ``ExceptT.run
  let p := if isRun then p0.getAppArgs.back!.consumeMData else p0
  return (p0, p, isRun)

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program (under `ExceptT.run` when `run` is given) has head constant `f`.
-/
elab "ev_head " run:("run ")? f:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let (_, p, isRun) ← goalProgram t
  if run.isSome != isRun then throwError "run mismatch"
  let n ← resolveGlobalConstNoOverload f
  unless p.getAppFn.constName? == some n do throwError "head mismatch"

open Lean Elab Tactic Meta in
/-- Unfold the head constant of the goal's program when it is a Sail specification function. -/
elab "ev_unfold_head" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let (_, p, _) ← goalProgram t
  let some n := p.getAppFn.constName? | throwError "no head constant"
  unless (`ArmFull.Functions).isPrefixOf n do throwError "head {n} is not a Sail function"
  evalTactic (← `(tactic| unfold $(mkIdent n):ident))

open Lean Elab Tactic Meta in
/-- Case-split a `match` program on its first discriminant (generalizing a non-variable). -/
elab "ev_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let some app ← matchMatcherApp? p | throwError "not a match"
  -- closed small discriminants (e.g. a Sail constant `SPEMaxRecordSize : Nat := 64` against literal
  -- patterns):
  -- reduce the match at default transparency instead of case-splitting a numeric type
  if app.discrs.all (fun d => !d.hasFVar && !d.hasMVar && sizeUpTo 200 d < 200) then
    if let Lean.Meta.ReduceMatcherResult.reduced e ← withTransparency .default (
        Lean.Meta.reduceMatcher? p) then
      let (p0, _, isRun) ← goalProgram t
      let e := e.headBeta
      let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
      replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]
      return
  let d := app.discrs[0]!
  if d.isFVar then
    let subgoals ← g.cases d.fvarId!
    replaceMainGoal (subgoals.toList.map (·.mvarId))
  else if (← isConstructorApp (← whnfR d)) || d.isRawNatLit || d.isAppOf ``OfNat.ofNat then
    evalTactic (← `(tactic| dsimp -zeta only))
  else
    let (fvs, g') ← g.generalize #[{ expr := d }]
    let subgoals ← g'.cases fvs[0]!
    replaceMainGoal (subgoals.toList.map (·.mvarId))

open Lean Elab Tactic Meta in
/-- Case-split a `casesOn`/`rec` program on its major premise; iota-reduce it once that is a
constructor. -/
elab "ev_casesOn" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let majorIdx ← if isCasesOnRecursor (← getEnv) n then do
      let ind ← getConstInfoInduct n.getPrefix
      pure (ind.numParams + 1 + ind.numIndices)
    else match (← getEnv).find? n with
      | some (.recInfo r) => pure (r.numParams + r.numMotives + r.numMinors + r.numIndices)
      | _ => throwError "not casesOn/rec"
  let args := p.getAppArgs
  unless majorIdx < args.size do throwError "partial casesOn"
  let major := args[majorIdx]!
  if (← isConstructorApp (← whnfR major)) then
    -- iota-reduce the eliminator in place (dsimp does not reduce a raw `.rec`)
    let p' ← whnfCore (mkAppN f (args.set! majorIdx (← whnfR major)))
    if p' == p then throwError "no iota progress"
    let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push p') else p'
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]
    return
  let (fvs, g') ← g.generalize #[{ expr := major }]
  let subgoals ← g'.cases fvs[0]!
  replaceMainGoal (subgoals.toList.map (·.mvarId))

open Lean Elab Tactic Meta in
/-- Restate `P p` for an ExceptT program `p` (its `.run` reduced away) as `P (ExceptT.run p)`. -/
elab "ev_asrun" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  if p.getAppFn.constName? == some ``ExceptT.run then throwError "already run"
  let pt ← whnfR (← instantiateMVars (← inferType p))
  let some (ε, α) := (match pt.getAppFn.constName?, pt.getAppArgs with
      | some ``ExceptT, #[ε, _, α] => some (ε, α)
      | _, _ => none) | throwError "not an ExceptT program"
  let runP ← mkAppOptM ``ExceptT.run #[ε, none, α, p]
  let newT := mkAppN t.getAppFn (t.getAppArgs.pop.push runP)
  unless ← isDefEq newT t do throwError "restating failed"
  replaceMainGoal [← g.replaceTargetDefEq newT]

open Lean Elab Tactic Meta in
/-- Close a call `f args` with the generated lemma `pfx.f` when one exists. -/
elab "ev_known " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let lem := pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let pf := mkAppN (mkConst lem f.constLevels!) p.getAppArgs
  unless ← isDefEq (← inferType pf) t do throwError "lemma type mismatch for {n}"
  g.assign pf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is a call of a well-founded `f._unary` (a recursive Sail
function's wrapper
after `delta`). -/
elab "ev_head_unary" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let (_, p, _) ← goalProgram t
  let some n := p.getAppFn.constName? | throwError "no head"
  unless n.getString! == "_unary" do throwError "not _unary"

open Lean Elab Tactic Meta in
/-- A beta-redex program `(fun x => b) a` (a bind continuation applied to its value): beta-reduce it
in place,
so no primitive rule unifies against it (that unfolds the whole program). -/
elab "ev_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  unless p.getAppFn.isLambda do throwError "not a beta-redex"
  let p' := p.headBeta
  let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push p') else p'
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]

open Lean Elab Tactic Meta in
/-- A call of a local join point `jp args`, closed by its hypothesis `∀ xs, P (jp xs)`. -/
elab "ev_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  unless f.isFVar do throwError "head is not local"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let pf := mkAppN d.toExpr p.getAppArgs
    let ok ← try
        let ty ← inferType pf
        isDefEq ty t
      catch _ => pure false
    if ok then
      g.assign pf
      replaceMainGoal []
      return
  throwError "no hypothesis for the local call"


theorem jpG {β : Sort _} {H B : β → Prop} (v : β) (hv : H v) (h : ∀ jp, H jp → B jp) : B v := h v hv

open Lean Elab Tactic Meta in
/-- A `let`/`have` program. A program-valued binding (a `do` join point) is proved once: the goal
splits into
`∀ xs, P (v xs)` and the body over an abstract `jp` with that fact as a hypothesis, so sequential
`match`es
do not re-prove the shared continuation in every branch. A value binding is substituted. -/
elab "ev_jp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let .letE _ ty v b _ := p | throwError "not a let"
  let goalOf (e : Expr) : Expr :=
    let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0')
  -- program-valued: the binding's type ends in the program's own type
  let isProg ← forallTelescope ty fun _ r => do
    let pt ← inferType p
    isDefEq r pt
  unless isProg do
    replaceMainGoal [← g.replaceTargetDefEq (goalOf (b.instantiate1 v))]
    return
  let hv ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN v xs))
  let g1 ← mkFreshExprSyntheticOpaqueMVar hv
  let g2ty ← withLocalDeclD `jp ty fun c => do
    let hc ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs))
    withLocalDeclD `hjp hc fun h => do
      mkForallFVars #[c, h] (goalOf (b.instantiate1 c))
  let g2 ← mkFreshExprSyntheticOpaqueMVar g2ty
  -- `jpG v g1 g2`, not `g2 v g1`: instantiating an assigned head mvar beta-reduces it, which
  -- substitutes the
  -- join point's body for every use of `jp`/`hjp` (exponential in the number of nested join points)
  let H ← withLocalDeclD `jp ty fun c => do
    mkLambdaFVars #[c] (← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs)))
  let B ← withLocalDeclD `jp ty fun c => do mkLambdaFVars #[c] (goalOf (b.instantiate1 c))
  let u ← getLevel ty
  g.assign (mkAppN (mkConst ``jpG [u]) #[ty, H, B, v, g1, g2])
  let (_, g2') ← g2.mvarId!.introNP 2
  let arity ← forallTelescope ty fun xs _ => pure xs.size
  let (_, g1') ← g1.mvarId!.introNP arity
  replaceMainGoal [g1', g2']


end IsaWitness.ModelIface.Summary
