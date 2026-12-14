module
public import IsaWitness.Forms.Kit.Raises.Rules
public meta import Lean

/-!
# `rk_walk`: the raise-kind walk, one step per goal shape (D685/D686)

`rk_walk` proves `Prog.Raises rs p` goals with no search. The head of the program alone decides
each step:
* a head registered by `rk_rule head lemma` (a FAMILIES.tsv row): `apply lemma`;
* a head registered by `rk_unfold head` (a row with status `unfold`): unfold it one step;
  a kit `Prog`-valued head with neither is an error (the table is exactly the rows). Forms'
  own definitions (`IsaWitness.Forms.Impl.Forms.*`: form bodies, family helpers), projections, and
  definitions of other types (witness, spec, execSpec) are unfolded on the way to the head;
* a `Prog` constructor: the matching `Prog.Raises` constructor;
* `ite` / `dite` / `cond` / a matcher: `split`;
* a local continuation `k ..`: the hypothesis `∀ .., (k ..).Raises rs` in context.
Side goals: a membership `RaiseKind.of e ∈ rs` (the form's precise list) by `decide`; `∀`/`→`
by `intro`. Any other goal, or a head with no rule, is an error naming it: never a fallback.
The rules live in a persistent table; ct-1's generator emits the `rk_rule` / `rk_unfold`
commands from the FAMILIES.tsv rows, so the table and the rows are the same list.
-/

open Lean Meta Elab Tactic Command

namespace IsaWitness.Forms.Kit.Raises.Walk
public section

/-- A table entry: the head constant and its rule lemma (`none` = unfold one step). -/
meta initialize rkExt : SimplePersistentEnvExtension (Name × Option Name) (NameMap (Option Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

/-- Goal predicates owned by another library: predicate to the name of that library's one-step
tactic (deterministic; e.g. the DecodeEL0 FP `SafeRaises` stepper). -/
meta initialize delegateExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (p, t) => m.insert p t
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (p, t) => m.insert p t) m) {} }

/-- `rk_delegate pred tac`: a goal `pred ..` is stepped by the one-step tactic `tac`. -/
syntax (name := rkDelegate) "rk_delegate " ident ident : command
@[command_elab rkDelegate] meta def elabRkDelegate : CommandElab := fun stx => do
  let p ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  modifyEnv (delegateExt.addEntry · (p, stx[2].getId))

/-- `rk_rule head lemma`: at a `Raises` goal whose program head is `head`, apply `lemma`. -/
syntax (name := rkRule) "rk_rule " ident ident : command
/-- `rk_unfold head`: at a `Raises` goal whose program head is `head`, unfold it one step. -/
syntax (name := rkUnfold) "rk_unfold " ident : command

meta def addEntry (h : Name) (r : Option Name) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains h do throwErrorAt stx "rk_rule: unknown head {h}"
  if let some l := r then
    unless env.contains l do throwErrorAt stx "rk_rule: unknown lemma {l}"
  if (rkExt.getState env).contains h then throwErrorAt stx "rk_rule: {h} registered twice"
  modifyEnv (rkExt.addEntry · (h, r))

@[command_elab rkRule] meta def elabRkRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  addEntry h (some l) stx
@[command_elab rkUnfold] meta def elabRkUnfold : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  addEntry h none stx

meta def raisesName : Name := `IsaWitness.Std.Prog.Raises
meta def progName : Name := `IsaWitness.Std.Prog
/-- Forms' own definitions (form bodies, family helpers): owned by the Forms generator, unfolded
freely. Kit heads (outside this namespace) need a row. -/
meta def formsNs : Name := `IsaWitness.Forms.Impl.Forms

/-- The `Prog.Raises` constructor for a `Prog` constructor. -/
meta def ctorRule (c : Name) : Option Name :=
  match c with
  | `IsaWitness.Std.Prog.done => some `IsaWitness.Std.Prog.Raises.done
  | `IsaWitness.Std.Prog.setRegs => some `IsaWitness.Std.Prog.Raises.setRegs
  | `IsaWitness.Std.Prog.bump => some `IsaWitness.Std.Prog.Raises.bump
  | `IsaWitness.Std.Prog.skip => some `IsaWitness.Std.Prog.Raises.skip
  | `IsaWitness.Std.Prog.peek => some `IsaWitness.Std.Prog.Raises.peek
  | `IsaWitness.Std.Prog.choose => some `IsaWitness.Std.Prog.Raises.choose
  | `IsaWitness.Std.Prog.test => some `IsaWitness.Std.Prog.Raises.test
  | `IsaWitness.Std.Prog.call => some `IsaWitness.Std.Prog.Raises.call
  | `IsaWitness.Std.Prog.raise => some `IsaWitness.Std.Prog.Raises.raise
  | _ => none

meta def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { synthAssignedInstances := false }

/-- Where exposure stops: a registered head, a `Prog` constructor, or a split point. -/
meta def isStop (h : Name) : MetaM Bool := do
  if (ctorRule h).isSome || (rkExt.getState (← getEnv)).contains h then return true
  return h == ``ite || h == ``dite || h == ``cond || (← isMatcher h)

/-- Unfolds plumbing (definitions, projections of definitions) at the head of `e` until a stop
head or a local appears; deterministic, bounded. -/
meta partial def expose (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "rk_walk: exposing the head ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if let .proj n i v := e.getAppFn then
    let v' ← expose v (fuel - 1)
    if v' == v then return e
    return ← expose (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  let some h := e.getAppFn.constName? | return e
  if ← isStop h then return e
  if (← getEnv).isConstructor h then return e
  -- strict table: a `Prog`-valued head unfolds only through its own row (`rk_unfold`), so it
  -- stops here; plumbing of other types (witness, spec, execSpec) unfolds freely
  if (← whnfR (← inferType e)).isConstOf progName && (← getProjectionFnInfo? h).isNone &&
      !(formsNs.isPrefixOf h) then
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => expose e' (fuel - 1)
  | none => return e

/-- Unfolds a case list to its `::` / `[]` literal (case wrappers need no row). -/
meta partial def exposeList (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "rk_walk: exposing the case list ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if e.isAppOf ``List.cons || e.isAppOf ``List.nil then return e
  if let .proj n i v := e.getAppFn then
    let v' ← exposeList v (fuel - 1)
    if v' == v then return e
    return ← exposeList (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => exposeList e' (fuel - 1)
  | none => return e

/-- The case goal `∀ c ∈ L, ∀ real [_] (x), (c.prog real x).Raises rs`: `L` exposed to its
`::` / `[]` literal, then the generic case lemma (the lawful variant when the statement binds
`SailReal.Laws`). Any case wrapper works; no per-wrapper row. -/
meta def caseStep? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let .forallE cn cty b bi := t | return none
  let .forallE hn hc rest hbi := b | return none
  unless hc.isAppOfArity ``Membership.mem 5 && hc.hasLooseBVar 0 do return none
  let args := hc.getAppArgs
  let l := args[3]!
  if l.hasLooseBVars then return none
  let l' ← exposeList l
  let some h :=
      l'.getAppFn.constName? | throwError "rk_walk: case list has no literal head{indentExpr l'}"
  let laws := match rest with
    | .forallE _ _ (.forallE _ _ (.forallE _ _ _ .instImplicit) .instImplicit) _ => true
    | _ => false
  let lem ← match h with
    | ``List.cons => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesConsLaws else
                       ``IsaWitness.Forms.Kit.Raises.Rules.casesCons)
    | ``List.nil => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesNilLaws else
                      ``IsaWitness.Forms.Kit.Raises.Rules.casesNil)
    | _ => throwError "rk_walk: case list head {h} is not a list literal"
  let hc' := mkAppN hc.getAppFn (args.set! 3 l')
  let g ← g.replaceTargetDefEq (.forallE cn cty (.forallE hn hc' rest hbi) bi)
  return some (← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false })

/-- Kinds discharged by membership goals, recorded while `rk_walk?` runs (the precise-kinds dump).
  -/
meta initialize kindsRef : IO.Ref (Option (Array Name)) ← IO.mkRef none

meta def recordKind (el : Expr) : MetaM Unit := do
  let some acc ← kindsRef.get | return
  let el ← whnfD el
  let some c :=
      el.getAppFn.constName? | throwError "rk_walk?: raise kind is not a constructor{indentExpr el}"
  unless c.getPrefix == ``IsaWitness.Std.RaiseKind do return
  unless acc.contains c do kindsRef.set (some (acc.push c))

/-- One step at `g`, chosen by the goal's shape. Throws (naming the head) when no rule applies. -/
theorem ite_elim {α : Type _} {P : α → Prop} {c : Prop} [Decidable c] {a b : α}
    (ht : c → P a) (hf : ¬ c → P b) : P (if c then a else b) := by
  split
  · exact ht ‹_›
  · exact hf ‹_›

theorem dite_elim {α : Type _} {P : α → Prop} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α}
    (ht : ∀ h, P (a h)) (hf : ∀ h, P (b h)) : P (if h : c then a h else b h) := by
  split
  · exact ht ‹_›
  · exact hf ‹_›

theorem cond_elim {α : Type _} {P : α → Prop} {c : Bool} {a b : α}
    (ht : c = true → P a) (hf : c = false → P b) : P (cond c a b) := by
  cases c
  · exact hf rfl
  · exact ht rfl

meta def pruneDead (gs : List MVarId) : TacticM (List MVarId) := do
  let mut live : Array MVarId := #[]
  for g in gs do
    if ← g.withContext (g.contradictionCore {}) then
      continue
    live := live.push g
  return live.toList

meta def step (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if let some gs ← caseStep? g t then return gs
  if t.isForall then
    let (_, g') ← g.intro1
    return [g']
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if t.isAppOfArity ``Eq 3 then
    unless ← isDefEq t.appFn!.appArg! t.appArg! do
        throwError "rk_walk: equation is not rfl{indentExpr t}"
    g.assign (← mkEqRefl t.appArg!)
    return []
  if let some p := t.getAppFn.constName? then
    if let some tac := (delegateExt.getState (← getEnv)).find? p then
      let stx ← match Parser.runParserCategory (← getEnv) `tactic tac.toString with
        | .ok stx => pure stx
        | .error e => throwError "rk_walk: delegate tactic {tac} does not parse: {e}"
      return ← evalTacticAt stx g
  if t.isAppOf ``Membership.mem then
    -- the element `RaiseKind.of e` reduces to a payload-free kind: close the goal over it first
    let args := t.getAppArgs
    if args.size == 5 then recordKind args[4]!
    let g ← if args.size == 5 && args[4]!.hasFVar then
        let el ← whnfD args[4]!
        if el.hasFVar then throwError "rk_walk: raise kind still mentions a variable{indentExpr el}"
        g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 el))
      else pure g
    let [] ← evalTacticAt (← `(tactic| decide)) g
      | throwError "rk_walk: decide left goals"
    return []
  if t.isAppOf ``IsaWitness.Std.Prog.NoRaise then
    return ← applyConst g ``IsaWitness.Forms.Kit.Raises.Rules.noRaise
        -- `raises_ok`: walk `Raises []`
  unless t.isAppOf raisesName do
    throwError "rk_walk: no rule for the goal{indentExpr t}"
  let args := t.getAppArgs
  let p ← expose args.back!.consumeMData.headBeta
  let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p))
  let fn := p.getAppFn
  if fn.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless (← whnfR d.type).isForall do continue
      if let some gs ← observing? (g.apply (mkFVar d.fvarId)) then
        if gs.isEmpty then return []
    throwError "rk_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "rk_walk: program head is not a constant{indentExpr p}"
  if let some r := ctorRule h then return ← applyConst g r
  match (rkExt.getState (← getEnv)).find? h with
  | some (some l) => return ← applyConst g l
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition?
        p) | throwError "rk_walk: cannot unfold {h}"
    return [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))]
  | none =>
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      if h == ``ite && p.getAppNumArgs >= 5 &&
          !p.getAppArgs[1]!.hasFVar && !p.getAppArgs[2]!.hasFVar then
        let a := p.getAppArgs
        let rest := a.extract 5 a.size
        let d ← whnf a[2]!
        if d.isAppOf ``Decidable.isTrue then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[3]! rest).headBeta))]
        if d.isAppOf ``Decidable.isFalse then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[4]! rest).headBeta))]
      if h == ``cond && p.getAppNumArgs >= 4 && !p.getAppArgs[1]!.hasFVar then
        let a := p.getAppArgs
        let rest := a.extract 4 a.size
        let b ← whnf a[1]!
        if b.isConstOf ``Bool.true then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[2]! rest).headBeta))]
        if b.isConstOf ``Bool.false then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[3]! rest).headBeta))]
      if h == ``ite && p.getAppNumArgs == 5 then
        let gs ← (← applyConst g ``ite_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      if h == ``dite && p.getAppNumArgs == 5 then
        let gs ← (← applyConst g ``dite_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      if h == ``cond && p.getAppNumArgs == 4 then
        let gs ← (← applyConst g ``cond_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      let some gs ← splitTarget? g | throwError "walk: split failed at {h}"
      return ← pruneDead gs
    throwError "rk_walk: no FAMILIES row for head {h}{indentExpr p}"

meta partial def walk (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step g do walk g'

/-- `rk_walk`: proves every open goal by the walk, or fails naming the first head without a rule. -/
elab "rk_walk" : tactic => do
  for g in ← getUnsolvedGoals do walk g
  setGoals []

/-- `rk_walk?`: `rk_walk`, also logging `rk_kinds: k,..` — the raise kinds its membership goals
named, i.e. the minimal `raiseKinds` this proof needs (the generator emits exactly these). -/
elab "rk_walk?" : tactic => do
  kindsRef.set (some #[])
  try
    for g in ← getUnsolvedGoals do walk g
    setGoals []
    let ks := ((← kindsRef.get).getD #[]).map (fun n =>
        match n with | .str _ c => c | _ => n.toString) |>.qsort (· < ·)
    logInfo m!"rk_kinds: {String.intercalate "," ks.toList}"
  finally
    kindsRef.set none

end
end IsaWitness.Forms.Kit.Raises.Walk
