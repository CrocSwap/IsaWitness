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
    if ← g.withContext (g.contradictionCore {}) then
      continue
    live := live.push g
  return live.toList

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

meta def userLocsName : Name := `IsaWitness.Forms.Impl.UserView.userLocs

/-- Unfold `ws` to see if it is `userLocs` or `userLocs ++ tail` (without unfolding `userLocs`). -/
meta partial def exposeWsShape (e : Expr) (fuel : Nat := 30) : MetaM Expr := do
  if fuel = 0 then return e
  let e ← whnfCore e
  if let .proj n i v := e.getAppFn then
    let v_e ← exposeWsShape v (fuel - 1)
    if v_e != v then return ← exposeWsShape (mkAppN (.proj n i v_e) e.getAppArgs) (fuel - 1)
  let some h := e.getAppFn.constName? | return e
  if h == userLocsName || h == ``List.append || h == ``HAppend.hAppend ||
      h == ``List.cons || h == ``List.nil then
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e_u => exposeWsShape e_u (fuel - 1)
  | none => return e

/-- Returns `some none` if `ws` is `userLocs`, `some (some tail)` if `ws` is `userLocs ++ tail`. -/
meta def matchUserLocs? (ws : Expr) : MetaM (Option (Option Expr)) := do
  let e ← exposeWsShape ws
  if e.isConstOf userLocsName then return some none
  if (e.isAppOf ``List.append || e.isAppOf ``HAppend.hAppend) && e.getAppNumArgs >= 2 then
    let a := e.getAppArgs
    let lhs ← exposeWsShape a[a.size - 2]!
    if lhs.isConstOf userLocsName then
      return some (some a[a.size - 1]!)
  return none

/-- Fast direct `List.Mem` table for any literal or `append` list (unfolding `ws` via `whnf`). -/
meta partial def buildMemTable (ws : Expr) : MetaM (Std.HashMap Expr Expr) := do
  let rec go (e : Expr) : MetaM (List (Expr × Expr)) := do
    let e ← whnf e
    if e.isAppOfArity ``List.cons 3 then
      let α := e.getAppArgs[0]!
      let hd := e.getAppArgs[1]!
      let tl := e.getAppArgs[2]!
      let headPf := mkApp3 (mkConst ``List.Mem.head [Level.zero]) α hd tl
      let rest ← go tl
      let tailPfs := rest.map fun (el, pf) =>
        (el, mkApp5 (mkConst ``List.Mem.tail [Level.zero]) α hd tl el pf)
      return (hd, headPf) :: tailPfs
    else
      return []
  let pairs ← go ws
  let mut tbl : Std.HashMap Expr Expr := {}
  for (el, pf) in pairs do
    if !tbl.contains el then tbl := tbl.insert el pf
  return tbl

meta def tryDirectMem (wsCache : IO.Ref (Std.HashMap Expr (Std.HashMap Expr Expr)))
    (g : MVarId) (t : Expr) : MetaM Bool := do
  unless t.isAppOfArity ``Membership.mem 5 do return false
  let args := t.getAppArgs
  let ws := args[3]!
  let el := args[4]!
  let tbl ← match (← wsCache.get).get? ws with
    | some tbl => pure tbl
    | none =>
      let tbl ← buildMemTable ws
      wsCache.modify (·.insert ws tbl)
      pure tbl
  if let some pf := tbl.get? el then
    if ← isDefEq (← inferType pf) t then
      g.assign pf
      return true
  let el_d ← whnfD el
  if el_d != el then
    if let some pf := tbl.get? el_d then
      if ← isDefEq (← inferType pf) t then
        g.assign pf
        return true
  return false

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
  if h == xFpName then
    let ws := rest.getAppArgs[3]!
    let d := fp'.appArg!
    match ← matchUserLocs? ws with
    | some none =>
      let pf := mkApp (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.xFp_sub_userLocs) d
      if ← isDefEq (← inferType pf) (← g.getType) then g.assign pf; return some []
    | some (some tail) =>
      let pf := mkApp2 (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.xFp_sub_userLocs_append)
        tail d
      if ← isDefEq (← inferType pf) (← g.getType) then g.assign pf; return some []
    | none => pure ()
    return some (← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.xFp_sub)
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
meta abbrev WsCache := IO.Ref (Std.HashMap Expr (Std.HashMap Expr Expr))

meta def closeGround (cache : IO.Ref (Std.HashMap Expr Expr)) (wsCache : WsCache)
    (g : MVarId) (t : Expr) :
    TacticM Unit := do
  if let some pf := (← cache.get).get? t then
    g.assign pf
    return
  if ← tryDirectMem wsCache g t then
    cache.modify (·.insert t (← instantiateMVars (mkMVar g)))
    return
  let [] ← evalTacticAt (← `(tactic| decide)) g
    | throwError "wk_walk: decide left goals{indentExpr t}"
  cache.modify (·.insert t (← instantiateMVars (mkMVar g)))

/-- One step at `g`, chosen by the goal's shape. -/
meta def step (cache : IO.Ref (Std.HashMap Expr Expr)) (wsCache : WsCache) (g : MVarId) :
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
      closeGround cache wsCache g t
      return []
    throwError "wk_walk: equation is not rfl{indentExpr t}"
  if t.isAppOf ``Membership.mem then
    let args := t.getAppArgs
    if args.size == 5 then
      let el := args[4]!
      if !el.hasFVar then
        closeGround cache wsCache g t
        return []
      let el' ← whnfD el
      let t' := mkAppN t.getAppFn (args.set! 4 el')
      let g ← g.replaceTargetDefEq t'
      if !el'.hasFVar then
        closeGround cache wsCache g t'
        return []
      if el'.isAppOf `IsaWitness.Std.Loc.gpr then
        let ws := args[3]!
        match ← matchUserLocs? ws with
        | some none =>
          let pf := mkApp (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.gpr_mem_userLocs) el'.appArg!
          if ← isDefEq (← inferType pf) t' then g.assign pf; return []
        | some (some tail) =>
          let pf := mkApp2 (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.gpr_mem_userLocs_append)
            tail el'.appArg!
          if ← isDefEq (← inferType pf) t' then g.assign pf; return []
        | none => pure ()
        return ← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.gpr_mem_of_all
      if el'.isAppOf `IsaWitness.Std.Loc.z then
        let ws := args[3]!
        match ← matchUserLocs? ws with
        | some none =>
          let pf := mkApp (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.z_mem_userLocs) el'.appArg!
          if ← isDefEq (← inferType pf) t' then g.assign pf; return []
        | some (some tail) =>
          let pf := mkApp2 (mkConst ``IsaWitness.Forms.Kit.Writes.Rules.z_mem_userLocs_append)
            tail el'.appArg!
          if ← isDefEq (← inferType pf) t' then g.assign pf; return []
        | none => pure ()
        return ← applyConst g ``IsaWitness.Forms.Kit.Writes.Rules.z_mem_of_all
      if let some gs ← splitTarget? g then return ← pruneDead gs
      throwError "wk_walk: write loc still mentions a variable{indentExpr el'}"
    closeGround cache wsCache g t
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
      let some gs ← splitTarget? g | throwError "wk_walk: split failed at {h}"
      return ← pruneDead gs
    throwError "wk_walk: no wk_rule/wk_unfold row for head {h}{indentExpr p}"

meta partial def walk (cache : IO.Ref (Std.HashMap Expr Expr)) (wsCache : WsCache)
    (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step cache wsCache g do walk cache wsCache g'

/-- `wk_walk`: proves every open goal by the walk, or fails naming the first head without a rule. -/
elab "wk_walk" : tactic => do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let wsCache ← IO.mkRef ({} : Std.HashMap Expr (Std.HashMap Expr Expr))
  for g in ← getUnsolvedGoals do walk cache wsCache g
  setGoals []

end
end IsaWitness.Forms.Kit.Writes.Walk
