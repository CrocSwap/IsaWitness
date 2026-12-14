module
public import IsaWitness.Forms.Kit.Choices.Heads
public import IsaWitness.Forms.Kit.Raises.Rules
public meta import Lean

/-!
# `ch_walk`: the choice-site walk (D924: per-form `choices_ok`)

Walks `Prog.ChoiceSites cs p` using direct `List.Mem.head`/`tail` membership lookup
(fast D906/D907 shape, avoiding `decide` on every `choose` node).
-/

open Lean Meta Elab Tactic Command

namespace IsaWitness.Forms.Kit.Choices.Walk
public section

meta initialize chExt :
    SimplePersistentEnvExtension (Name × Option Name) (NameMap (Option Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

syntax (name := chRule) "ch_rule " ident ident : command
syntax (name := chUnfold) "ch_unfold " ident : command

meta def addEntry (h : Name) (r : Option Name) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains h do throwErrorAt stx "ch_rule: unknown head {h}"
  if let some l := r then
    unless env.contains l do throwErrorAt stx "ch_rule: unknown lemma {l}"
  if (chExt.getState env).contains h then throwErrorAt stx "ch_rule: {h} registered twice"
  modifyEnv (chExt.addEntry · (h, r))

@[command_elab chRule] meta def elabChRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  addEntry h (some l) stx
@[command_elab chUnfold] meta def elabChUnfold : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  addEntry h none stx

meta def choicesName : Name := `IsaWitness.Std.Prog.ChoiceSites
meta def progName : Name := `IsaWitness.Std.Prog
meta def formsNs : Name := `IsaWitness.Forms.Impl.Forms

meta def ctorRule (c : Name) : Option Name :=
  match c with
  | `IsaWitness.Std.Prog.done => some `IsaWitness.Forms.Kit.Choices.Rules.done
  | `IsaWitness.Std.Prog.setRegs => some `IsaWitness.Forms.Kit.Choices.Rules.setRegs
  | `IsaWitness.Std.Prog.bump => some `IsaWitness.Forms.Kit.Choices.Rules.bump
  | `IsaWitness.Std.Prog.skip => some `IsaWitness.Forms.Kit.Choices.Rules.skip
  | `IsaWitness.Std.Prog.peek => some `IsaWitness.Forms.Kit.Choices.Rules.peek
  | `IsaWitness.Std.Prog.choose => some `IsaWitness.Forms.Kit.Choices.Rules.choose
  | `IsaWitness.Std.Prog.test => some `IsaWitness.Forms.Kit.Choices.Rules.test
  | `IsaWitness.Std.Prog.call => some `IsaWitness.Forms.Kit.Choices.Rules.call
  | `IsaWitness.Std.Prog.raise => some `IsaWitness.Forms.Kit.Choices.Rules.raise
  | _ => none

meta def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { synthAssignedInstances := false }

meta def isStop (h : Name) : MetaM Bool := do
  if (ctorRule h).isSome || (chExt.getState (← getEnv)).contains h then return true
  return h == ``ite || h == ``dite || h == ``cond || (← isMatcher h)

meta partial def expose (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "ch_walk: exposing the head ran out of fuel{indentExpr e}"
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

meta partial def exposeList (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "ch_walk: exposing list ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if e.isAppOf ``List.cons || e.isAppOf ``List.nil then return e
  if let .proj n i v := e.getAppFn then
    let v' ← exposeList v (fuel - 1)
    if v' == v then return e
    return ← exposeList (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => exposeList e' (fuel - 1)
  | none => return e

meta def caseStep? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let .forallE cn cty b bi := t | return none
  let .forallE hn hc rest hbi := b | return none
  unless hc.isAppOfArity ``Membership.mem 5 && hc.hasLooseBVar 0 do return none
  let args := hc.getAppArgs
  let l := args[3]!
  if l.hasLooseBVars then return none
  let l' ← exposeList l
  let some h := l'.getAppFn.constName?
    | throwError "ch_walk: case list has no literal head{indentExpr l'}"
  let laws := match rest with
    | .forallE _ _ (.forallE _ _ (.forallE _ _ _ .instImplicit) .instImplicit) _ => true
    | _ => false
  let lem ← match h with
    | ``List.cons => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesConsLaws else
                       ``IsaWitness.Forms.Kit.Raises.Rules.casesCons)
    | ``List.nil => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesNilLaws else
                      ``IsaWitness.Forms.Kit.Raises.Rules.casesNil)
    | _ => throwError "ch_walk: case list head {h} is not a list literal"
  let hc' := mkAppN hc.getAppFn (args.set! 3 l')
  let g ← g.replaceTargetDefEq (.forallE cn cty (.forallE hn hc' rest hbi) bi)
  return some (← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false })

/-- Direct `List.Mem.head`/`List.Mem.tail` proof of `x ∈ l` for ground `Nat` elements. -/
meta partial def mkListMem? (x l : Expr) (fuel : Nat := 300) : MetaM (Option Expr) := do
  if fuel = 0 then return none
  let l' ← whnfD l
  if l'.isAppOfArity ``List.cons 3 then
    let α := l'.getAppArgs[0]!
    let hd := l'.getAppArgs[1]!
    let tl := l'.getAppArgs[2]!
    if ← isDefEq x hd then
      return some (mkApp3 (mkConst ``List.Mem.head [levelZero]) α x tl)
    if let some prf ← mkListMem? x tl (fuel - 1) then
      return some (mkApp5 (mkConst ``List.Mem.tail [levelZero]) α x hd tl prf)
  return none

meta def step (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if let some gs ← caseStep? g t then return gs
  if t.isForall then
    let (_, g') ← g.intro1
    return [g']
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if t.isAppOf `IsaWitness.Forms.Kit.Choices.Fp.ArithChoices then
    let mut cs := t.appArg!
    for _ in [:8] do
      let t' := mkApp t.appFn! cs
      if let some inst ← observing? (synthInstance t') then
        g.assign inst
        return []
      let cs1 ← whnfCore cs
      if cs1 != cs then
        cs := cs1
        continue
      if let .proj n i v := cs.getAppFn then
        if let some v' ← withTransparency .all (unfoldDefinition? v) then
          cs := mkAppN (.proj n i v') cs.getAppArgs
          continue
      if let some cs' ← withTransparency .all (unfoldDefinition? cs) then
        cs := cs'
        continue
      break
    throwError "ch_walk: cannot synthesize ArithChoices{indentExpr t}"
  if t.isAppOfArity ``Eq 3 then
    if ← isDefEq t.appFn!.appArg! t.appArg! then
      g.assign (← mkEqRefl t.appArg!)
      return []
    if let some [] ← observing? (evalTacticAt (← `(tactic| decide)) g) then return []
    throwError "ch_walk: equation is not rfl/decide{indentExpr t}"
  if t.isAppOf ``Membership.mem then
    if ← g.contradictionCore {} then return []
    let args := t.getAppArgs
    if args.size == 5 then
      let l := args[3]!
      let x := args[4]!
      if let some prf ← observing? (do
          let some p ← mkListMem? x l | throwError ""
          return p) then
        g.assign prf
        return []
      if x.hasFVar then
        let el ← whnfD x
        if el.hasFVar then
          let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 el))
          if let some gs ← splitTarget? g' then return gs
          throwError "ch_walk: choice site still mentions a variable{indentExpr el}"
        let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 el))
        if let some prf ← observing? (do
            let some p ← mkListMem? el l | throwError ""
            return p) then
          g'.assign prf
          return []
    let [] ← evalTacticAt (← `(tactic| decide)) g
      | throwError "ch_walk: decide left goals"
    return []
  unless t.isAppOf choicesName do
    throwError "ch_walk: no rule for the goal{indentExpr t}"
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
    throwError "ch_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "ch_walk: program head is not a constant{indentExpr p}"
  if let some r := ctorRule h then return ← applyConst g r
  match (chExt.getState (← getEnv)).find? h with
  | some (some l) => return ← applyConst g l
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition? p)
      | throwError "ch_walk: cannot unfold {h}"
    return [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))]
  | none =>
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      let some gs ← splitTarget? g | throwError "ch_walk: split failed at {h}"
      return gs
    throwError "ch_walk: no ch_rule/ch_unfold row for head {h}{indentExpr p}"

meta partial def walk (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step g do walk g'

elab "ch_walk" : tactic => do
  for g in ← getUnsolvedGoals do walk g
  setGoals []

end
end IsaWitness.Forms.Kit.Choices.Walk
