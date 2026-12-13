module
public import IsaWitness.Forms.Kit.Writes.Heads
public import IsaWitness.Forms.Kit.Raises.Rules
public meta import Lean

/-!
# `wk_walk`: the write-footprint walk (cycle-design S3 V2, per-form `writes_ok`)

The `rk_walk` / `ds_walk` / `ck_walk` design at the goal `Prog.Writes ws p`: the head of the
program decides each step. The one side goal kind is footprint subset `∀ l ∈ fp, l ∈ ws`, which
decomposes `fp` into concrete `Loc`s (closed by `decide`) or `Loc.gpr i` / `Loc.z i` / `LdstKit.xFp`
(closed via `gpr_mem_of_all` / `z_mem_of_all` / `xFp_sub` + `decide`).
-/

open Lean Meta Elab Tactic Command

namespace IsaWitness.Forms.Kit.Writes.Walk
public section

/-- A table entry: the head constant and its rule lemma (`none` = unfold one step). -/
meta initialize wkExt :
    SimplePersistentEnvExtension (Name × Option Name) (NameMap (Option Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

/-- `wk_rule head lemma`: at a `Writes` goal whose program head is `head`, apply `lemma`. -/
syntax (name := wkRule) "wk_rule " ident ident : command
/-- `wk_unfold head`: at a `Writes` goal whose program head is `head`, unfold it one step. -/
syntax (name := wkUnfold) "wk_unfold " ident : command

meta def addEntry (h : Name) (r : Option Name) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains h do throwErrorAt stx "wk_rule: unknown head {h}"
  if let some l := r then
    unless env.contains l do throwErrorAt stx "wk_rule: unknown lemma {l}"
  if (wkExt.getState env).contains h then throwErrorAt stx "wk_rule: {h} registered twice"
  modifyEnv (wkExt.addEntry · (h, r))

@[command_elab wkRule] meta def elabWkRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  addEntry h (some l) stx
@[command_elab wkUnfold] meta def elabWkUnfold : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  addEntry h none stx

meta def writesName : Name := `IsaWitness.Std.Prog.Writes
meta def progName : Name := `IsaWitness.Std.Prog
meta def formsNs : Name := `IsaWitness.Forms.Impl.Forms
meta def xFpName : Name := `IsaWitness.Forms.Impl.LdstKit.xFp

/-- The `Prog.Writes` rule for a `Prog` constructor. -/
meta def ctorRule (c : Name) : Option Name :=
  match c with
  | `IsaWitness.Std.Prog.done => some `IsaWitness.Forms.Kit.Writes.Rules.done
  | `IsaWitness.Std.Prog.setRegs => some `IsaWitness.Forms.Kit.Writes.Rules.setRegs
  | `IsaWitness.Std.Prog.bump => some `IsaWitness.Forms.Kit.Writes.Rules.bump
  | `IsaWitness.Std.Prog.skip => some `IsaWitness.Forms.Kit.Writes.Rules.skip
  | `IsaWitness.Std.Prog.peek => some `IsaWitness.Forms.Kit.Writes.Rules.peek
  | `IsaWitness.Std.Prog.choose => some `IsaWitness.Forms.Kit.Writes.Rules.choose
  | `IsaWitness.Std.Prog.test => some `IsaWitness.Forms.Kit.Writes.Rules.test
  | `IsaWitness.Std.Prog.call => some `IsaWitness.Forms.Kit.Writes.Rules.call
  | `IsaWitness.Std.Prog.raise => some `IsaWitness.Forms.Kit.Writes.Rules.raise
  | _ => none

meta def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { synthAssignedInstances := false }

/-- Where exposure stops: a registered head, a `Prog` constructor, or a split point. -/
meta def isStop (h : Name) : MetaM Bool := do
  if (ctorRule h).isSome || (wkExt.getState (← getEnv)).contains h then return true
  return h == ``ite || h == ``dite || h == ``cond || (← isMatcher h)

/-- Unfolds plumbing at the head of `e` until a stop head or a local appears. -/
meta partial def expose (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "wk_walk: exposing the head ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if let .proj n i v := e.getAppFn then
    let v' ← expose v (fuel - 1)
    if v' == v then return e
    return ← expose (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  let some h := e.getAppFn.constName? | return e
  if ← isStop h then return e
  if (← getEnv).isConstructor h then return e
  if (← whnfR (← inferType e)).isConstOf progName && (← getProjectionFnInfo? h).isNone &&
      !(formsNs.isPrefixOf h) then
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => expose e' (fuel - 1)
  | none => return e

/-- Unfolds a case list to its `::` / `[]` literal. -/
meta partial def exposeList (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "wk_walk: exposing the case list ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if e.isAppOf ``List.cons || e.isAppOf ``List.nil then return e
  if let .proj n i v := e.getAppFn then
    let v' ← exposeList v (fuel - 1)
    if v' == v then return e
    return ← exposeList (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => exposeList e' (fuel - 1)
  | none => return e

/-- Unfolds a footprint expression until a list head, `xFp`, append, or split. -/
meta partial def exposeFp (e : Expr) (fuel : Nat := 100) : MetaM Expr := do
  if fuel = 0 then return e
  let e ← whnfCore e
  let some h := e.getAppFn.constName? | return e
  if h == ``List.nil || h == ``List.cons || h == ``List.append || h == ``HAppend.hAppend ||
      h == xFpName || h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => exposeFp e' (fuel - 1)
  | none => return e

/-- Prunes split branches with a contradictory hypothesis (e.g. `false = true`, `¬ rfl`). -/
meta def pruneDead (gs : List MVarId) : TacticM (List MVarId) := do
  let mut live : Array MVarId := #[]
  for g in gs do
    if let some [] ← observing? (evalTacticAt (← `(tactic| contradiction)) g) then
      continue
    live := live.push g
  return live.toList

/-- Handles `∀ l ∈ fp, l ∈ ws` by decomposing `fp` into concrete locs or `gpr`/`z` ranges. -/
meta def subStep? (g : MVarId) (t : Expr) : TacticM (Option (List MVarId)) := do
  let .forallE ln lty b bi := t | return none
  let .forallE hn hc rest hbi := b | return none
  unless hc.isAppOfArity ``Membership.mem 5 && rest.isAppOfArity ``Membership.mem 5 do
    return none
  unless hc.getAppArgs[4]! == .bvar 0 && rest.getAppArgs[4]! == .bvar 1 do return none
  let args := hc.getAppArgs
  let fp := args[3]!
  if fp.hasLooseBVars then return none
  let fp' ← exposeFp fp
  let hc' := mkAppN hc.getAppFn (args.set! 3 fp')
  let g ← g.replaceTargetDefEq (.forallE ln lty (.forallE hn hc' rest hbi) bi)
  let some h := fp'.getAppFn.constName? | return none
  if h == ``List.nil then return some (← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.sub_nil)
  if h == ``List.cons then return some (← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.sub_cons)
  if h == ``List.append || h == ``HAppend.hAppend then
    return some (← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.sub_append)
  if h == xFpName then return some (← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.xFp_sub)
  if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
    if let some gs ← splitTarget? g then return some (← pruneDead gs)
  if !fp'.hasFVar then
    if let some [] ← observing? (evalTacticAt (← `(tactic| decide)) g) then return some []
  throwError "wk_walk: cannot decompose footprint{indentExpr fp'}"

/-- The case goal `∀ c ∈ L, ∀ real [_] (x), P (c.prog real x)`. -/
meta def caseStep? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let .forallE cn cty b bi := t | return none
  let .forallE hn hc rest hbi := b | return none
  unless hc.isAppOfArity ``Membership.mem 5 && hc.hasLooseBVar 0 do return none
  let args := hc.getAppArgs
  let l := args[3]!
  if l.hasLooseBVars then return none
  let l' ← exposeList l
  let some h :=
      l'.getAppFn.constName? | throwError "wk_walk: case list has no literal head{indentExpr l'}"
  let laws := match rest with
    | .forallE _ _ (.forallE _ _ (.forallE _ _ _ .instImplicit) .instImplicit) _ => true
    | _ => false
  let lem ← match h with
    | ``List.cons => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesConsLaws else
                       ``IsaWitness.Forms.Kit.Raises.Rules.casesCons)
    | ``List.nil => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesNilLaws else
                      ``IsaWitness.Forms.Kit.Raises.Rules.casesNil)
    | _ => throwError "wk_walk: case list head {h} is not a list literal"
  let hc' := mkAppN hc.getAppFn (args.set! 3 l')
  let g ← g.replaceTargetDefEq (.forallE cn cty (.forallE hn hc' rest hbi) bi)
  return some (← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false })

/-- Closes a ground goal via a per-walk cache or `decide`. -/
meta def closeGround (cache : IO.Ref (Std.HashMap Expr Expr)) (g : MVarId) (t : Expr) :
    TacticM Unit := do
  if let some pf := (← cache.get).get? t then
    g.assign pf
    return
  let [] ← evalTacticAt (← `(tactic| decide)) g
    | throwError "wk_walk: decide left goals{indentExpr t}"
  cache.modify (·.insert t (← instantiateMVars (mkMVar g)))

/-- One step at `g`, chosen by the goal's shape. -/
meta def step (cache : IO.Ref (Std.HashMap Expr Expr)) (g : MVarId) :
    TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if let some gs ← subStep? g t then return gs
  if let some gs ← caseStep? g t then return gs
  if t.isForall then
    let (_, g') ← g.intro1
    return [g']
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if t.isAppOfArity ``Eq 3 then
    if ← isDefEq t.appFn!.appArg! t.appArg! then
      g.assign (← mkEqRefl t.appArg!)
      return []
    if !t.hasFVar then
      closeGround cache g t
      return []
    throwError "wk_walk: equation is not rfl{indentExpr t}"
  if t.isAppOf ``Membership.mem then
    let args := t.getAppArgs
    if args.size == 5 then
      let el := args[4]!
      if !el.hasFVar then
        closeGround cache g t
        return []
      let el' ← whnfD el
      let t' := mkAppN t.getAppFn (args.set! 4 el')
      let g ← g.replaceTargetDefEq t'
      if !el'.hasFVar then
        closeGround cache g t'
        return []
      if el'.isAppOf `IsaWitness.Std.Loc.gpr then
        return ← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.gpr_mem_of_all
      if el'.isAppOf `IsaWitness.Std.Loc.z then
        return ← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.z_mem_of_all
      if let some gs ← splitTarget? g then return ← pruneDead gs
      throwError "wk_walk: write loc still mentions a variable{indentExpr el'}"
    closeGround cache g t
    return []
  unless t.isAppOf writesName do
    throwError "wk_walk: no rule for the goal{indentExpr t}"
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
    throwError "wk_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "wk_walk: program head is not a constant{indentExpr p}"
  if let some r := ctorRule h then return ← applyConst g r
  match (wkExt.getState (← getEnv)).find? h with
  | some (some l) => return ← applyConst g l
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition?
        p) | throwError "wk_walk: cannot unfold {h}"
    return [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))]
  | none =>
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      let some gs ← splitTarget? g | throwError "wk_walk: split failed at {h}"
      return ← pruneDead gs
    throwError "wk_walk: no wk_rule/wk_unfold row for head {h}{indentExpr p}"

meta partial def walk (cache : IO.Ref (Std.HashMap Expr Expr)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step cache g do walk cache g'

/-- `wk_walk`: proves every open goal by the walk, or fails naming the first head without a rule. -/
elab "wk_walk" : tactic => do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  for g in ← getUnsolvedGoals do walk cache g
  setGoals []

end
end IsaWitness.Forms.Kit.Writes.Walk
