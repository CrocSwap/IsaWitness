module
public import IsaWitness.Forms.Kit.ViewQuiet.Heads
public import IsaWitness.Forms.Kit.Raises.Rules
public meta import Lean

/-!
# `vq_walk`: the view-quietness walk (cycle-design S3 V2, per-form `viewQuiet_ok`)

Walks `Prog.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm p`:
- At `setRegs _ fp k`: if `k` is `.done`, applies `setRegs_late late_done` (zero footprint check);
  otherwise applies `setRegs_disj` and closes `DisjFp fp` via the pre-proved lemmas in `Rules`.
- At `call c k`: checks if `PartTakenTerm (c s)` is `True` (terminal call, e.g. `.userSys (.hint)`)
  or `False` (non-terminal call, closed by `fun _ h => h`).
-/

open Lean Meta Elab Tactic Command

namespace IsaWitness.Forms.Kit.ViewQuiet.Walk
public section

meta initialize vqExt :
    SimplePersistentEnvExtension (Name × Option Name) (NameMap (Option Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

syntax (name := vqRule) "vq_rule " ident ident : command
syntax (name := vqUnfold) "vq_unfold " ident : command

meta def addEntry (h : Name) (r : Option Name) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains h do throwErrorAt stx "vq_rule: unknown head {h}"
  if let some l := r then
    unless env.contains l do throwErrorAt stx "vq_rule: unknown lemma {l}"
  if (vqExt.getState env).contains h then throwErrorAt stx "vq_rule: {h} registered twice"
  modifyEnv (vqExt.addEntry · (h, r))

@[command_elab vqRule] meta def elabVqRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  addEntry h (some l) stx
@[command_elab vqUnfold] meta def elabVqUnfold : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  addEntry h none stx

meta def vqName : Name := `IsaWitness.Forms.Kit.ViewQuiet.Rules.VQ
meta def vqRawName : Name := `IsaWitness.Std.Prog.ViewQuietTS
meta def progName : Name := `IsaWitness.Std.Prog
meta def formsNs : Name := `IsaWitness.Forms.Impl.Forms
meta def xFpName : Name := `IsaWitness.Forms.Impl.LdstKit.xFp

meta def ctorRule (c : Name) : Option Name :=
  match c with
  | `IsaWitness.Std.Prog.done => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.done
  | `IsaWitness.Std.Prog.bump => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.bump
  | `IsaWitness.Std.Prog.skip => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.skip
  | `IsaWitness.Std.Prog.peek => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.peek
  | `IsaWitness.Std.Prog.choose => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.choose
  | `IsaWitness.Std.Prog.test => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.test
  | `IsaWitness.Std.Prog.raise => some `IsaWitness.Forms.Kit.ViewQuiet.Rules.raise
  | _ => none

meta def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { synthAssignedInstances := false }

meta def isStop (h : Name) : MetaM Bool := do
  if (ctorRule h).isSome || h == `IsaWitness.Std.Prog.setRegs || h == `IsaWitness.Std.Prog.call ||
      (vqExt.getState (← getEnv)).contains h then return true
  return h == ``ite || h == ``dite || h == ``cond || (← isMatcher h)

meta partial def expose (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "vq_walk: exposing the head ran out of fuel{indentExpr e}"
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
  if fuel = 0 then throwError "vq_walk: exposing the case list ran out of fuel{indentExpr e}"
  let e ← whnfCore e
  if e.isAppOf ``List.cons || e.isAppOf ``List.nil then return e
  if let .proj n i v := e.getAppFn then
    let v' ← exposeList v (fuel - 1)
    if v' == v then return e
    return ← exposeList (mkAppN (.proj n i v') e.getAppArgs) (fuel - 1)
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => exposeList e' (fuel - 1)
  | none => return e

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


meta def caseStep? (g : MVarId) (t : Expr) : MetaM (Option (List MVarId)) := do
  let .forallE cn cty b bi := t | return none
  let .forallE hn hc rest hbi := b | return none
  unless hc.isAppOfArity ``Membership.mem 5 && hc.hasLooseBVar 0 do return none
  let args := hc.getAppArgs
  let l := args[3]!
  if l.hasLooseBVars then return none
  let l' ← exposeList l
  let some h :=
      l'.getAppFn.constName? | throwError "vq_walk: case list has no literal head{indentExpr l'}"
  let laws := match rest with
    | .forallE _ _ (.forallE _ _ (.forallE _ _ _ .instImplicit) .instImplicit) _ => true
    | _ => false
  let lem ← match h with
    | ``List.cons => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesConsLaws else
                       ``IsaWitness.Forms.Kit.Raises.Rules.casesCons)
    | ``List.nil => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesNilLaws else
                      ``IsaWitness.Forms.Kit.Raises.Rules.casesNil)
    | _ => throwError "vq_walk: case list head {h} is not a list literal"
  let hc' := mkAppN hc.getAppFn (args.set! 3 l')
  let g ← g.replaceTargetDefEq (.forallE cn cty (.forallE hn hc' rest hbi) bi)
  return some (← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false })

meta def preDisj : Array Name := #[
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_see,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_fpsr,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_sp,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_spe,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_bTypeNext,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_bTypeCompatible,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_branchtypetaken,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_target,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_gcspr,
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_xFp
]

/-- Closes `DisjFp fp` or `DisjLoc l`. -/
meta partial def closeDisj (g : MVarId) : TacticM Unit := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  for l in preDisj do
    if let some [] ← observing? (withTransparency .reducible (applyConst g l)) then return
  if t.isAppOf ``IsaWitness.Forms.Kit.ViewQuiet.Rules.DisjLoc then
    let el ← whnfD t.appArg!
    let g ← g.replaceTargetDefEq (mkApp t.appFn! el)
    if el.isAppOf `IsaWitness.Std.Loc.gpr then
      let [] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_gpr | throwError "vq_walk"
      return
    if el.isAppOf `IsaWitness.Std.Loc.z then
      let [] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_z | throwError "vq_walk"
      return
    if !el.hasFVar then
      let [gh] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_of_bool
        | throwError "vq_walk: disj_of_bool"
      let [] ← evalTacticAt (← `(tactic| decide)) gh
        | throwError "vq_walk: decide disj loc"
      return
    if let some gs ← splitTarget? g then
      for g' in ← pruneDead gs do closeDisj g'
      return
    throwError "vq_walk: cannot prove DisjLoc{indentExpr el}"
  if t.isAppOf ``IsaWitness.Forms.Kit.ViewQuiet.Rules.DisjFp then
    let fp ← exposeFp t.appArg!
    let g ← g.replaceTargetDefEq (mkApp t.appFn! fp)
    let some h := fp.getAppFn.constName? | throwError "vq_walk: bad fp{indentExpr fp}"
    if h == ``List.nil then
      let [] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_nil | throwError "vq_walk"
      return
    if h == ``List.cons then
      let [g1, g2] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_cons
        | throwError "vq_walk"
      closeDisj g1; closeDisj g2; return
    if h == ``List.append || h == ``HAppend.hAppend then
      let [g1, g2] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_append
        | throwError "vq_walk"
      closeDisj g1; closeDisj g2; return
    if h == xFpName then
      let [] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.disj_xFp | throwError "vq_walk"
      return
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      let some gs ← splitTarget? g | throwError "vq_walk: split fp failed{indentExpr fp}"
      for g' in ← pruneDead gs do closeDisj g'
      return
    if !fp.hasFVar then
      let [] ← evalTacticAt
        (← `(tactic| (unfold IsaWitness.Forms.Kit.ViewQuiet.Rules.DisjFp; decide))) g
        | throwError "vq_walk: decide disj fp"
      return
    throwError "vq_walk: cannot prove DisjFp{indentExpr fp}"
  throwError "vq_walk: unexpected disj goal{indentExpr t}"

/-- Recursively proves `Prog.Calls [] p` or `Prog.Raises [.undefined, .see, .unpredictable] p`. -/
meta partial def closeLatePart (isCalls : Bool) (g : MVarId) : TacticM Unit := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then
    let (_, g') ← g.intro1
    closeLatePart isCalls g'
    return
  let args := t.getAppArgs
  let p ← expose args.back!.consumeMData.headBeta
  let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p))
  let some h := p.getAppFn.constName? | throwError "vq_walk: late non-const{indentExpr p}"
  let ns := if isCalls then `IsaWitness.Std.Prog.Calls else `IsaWitness.Std.Prog.Raises
  let stepCtor (c : Name) : Option Name :=
    match c with
    | `IsaWitness.Std.Prog.done => some (ns ++ `done)
    | `IsaWitness.Std.Prog.setRegs => some (ns ++ `setRegs)
    | `IsaWitness.Std.Prog.bump => some (ns ++ `bump)
    | `IsaWitness.Std.Prog.skip => some (ns ++ `skip)
    | `IsaWitness.Std.Prog.peek => some (ns ++ `peek)
    | `IsaWitness.Std.Prog.choose => some (ns ++ `choose)
    | `IsaWitness.Std.Prog.test => some (ns ++ `test)
    | `IsaWitness.Std.Prog.raise => some (ns ++ `raise)
    | _ => none
  if let some r := stepCtor h then
    let gs ← applyConst g r
    for g' in gs do
      if !isCalls && h == `IsaWitness.Std.Prog.raise then
        let [] ← evalTacticAt (← `(tactic| (intro _; decide))) g'
          | throwError "vq_walk: late raise"
      else
        closeLatePart isCalls g'
    return
  if let some p' ← withTransparency .all (unfoldDefinition? p) then
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))
    closeLatePart isCalls g'
    return
  if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
    let some gs ← splitTarget? g | throwError "vq_walk: late split failed{indentExpr p}"
    for g' in gs do closeLatePart isCalls g'
    return
  throwError "vq_walk: cannot close late {h}{indentExpr p}"

/-- Closes `Prog.Late k` (tails with no calls and only non-exceptionTaken raises). -/
meta def closeLate (g : MVarId) : TacticM Unit := g.withContext do
  let [gc, gr] ← applyConst g ``And.intro | throwError "vq_walk: And.intro on Late"
  closeLatePart true gc
  closeLatePart false gr

/-- Closes `StrictVQ p` for the two prefixes used with `Prog.thenProg`. -/
meta def closeStrict (g : MVarId) (t : Expr) : TacticM Unit := g.withContext do
  if let some [] ← observing? (applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.strict_writeV)
  then
    return
  if let some [] ← observing? (applyConst g
  ``IsaWitness.Forms.Kit.ViewQuiet.Rules.strict_speSIMDFPTail) then
    return
  throwError "vq_walk: no StrictVQ lemma for{indentExpr t}"

meta def step (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOf ``IsaWitness.Forms.Kit.ViewQuiet.Rules.StrictVQ then
    closeStrict g t
    return []
  if t.isAppOf ``IsaWitness.Forms.Kit.ViewQuiet.Rules.DisjFp ||
      t.isAppOf ``IsaWitness.Forms.Kit.ViewQuiet.Rules.DisjLoc then
    try closeDisj g
    catch e =>
      if let some [] ← observing? (evalTacticAt (← `(tactic| contradiction)) g) then return []
      throw e
    return []
  if t.isAppOf `IsaWitness.Std.Prog.Late then
    closeLate g
    return []
  if let some gs ← caseStep? g t then return gs
  if t.isForall then
    let (_, g') ← g.intro1
    return [g']
  if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if t.isAppOfArity ``Eq 3 then
    unless ← isDefEq t.appFn!.appArg! t.appArg! do
      throwError "vq_walk: equation is not rfl{indentExpr t}"
    g.assign (← mkEqRefl t.appArg!)
    return []
  if t.isAppOf vqRawName then
    return ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.of_vq
  unless t.isAppOf vqName do
    throwError "vq_walk: no rule for the goal{indentExpr t}"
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
    throwError "vq_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "vq_walk: program head is not a constant{indentExpr p}"
  if h == `IsaWitness.Std.Prog.setRegs then
    let k := p.getAppArgs.back!
    let k' ← expose k
    if k'.isConstOf `IsaWitness.Std.Prog.done then
      let [gl] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.setRegs_late
        | throwError "vq_walk: setRegs_late"
      gl.assign (mkConst ``IsaWitness.Forms.Kit.ViewQuiet.Rules.late_done)
      return []
    if let some gk ← observing? (do
        let [gd, gk] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.setRegs_disj
          | throwError ""
        closeDisj gd
        return gk) then
      return [gk]
    return ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.setRegs_late
  if h == `IsaWitness.Std.Prog.call then
    if let some gk ← observing? (do
        let [gc, gk] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.call_nonTerm
          | throwError ""
        let [] ← evalTacticAt (← `(tactic| (intro _ h; exact h))) gc | throwError ""
        return gk) then
      return [gk]
    if let some gk ← observing? (do
        let [gc, gk] ← applyConst g ``IsaWitness.Forms.Kit.ViewQuiet.Rules.call_term
          | throwError ""
        let [] ← evalTacticAt (← `(tactic| (intro _; trivial))) gc | throwError ""
        return gk) then
      return [gk]
    throwError "vq_walk: call neither nonTerm nor term{indentExpr p}"
  if let some r := ctorRule h then return ← applyConst g r
  match (vqExt.getState (← getEnv)).find? h with
  | some (some l) => return ← applyConst g l
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition? p)
      | throwError "vq_walk: cannot unfold {h}"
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
    throwError "vq_walk: no vq_rule/vq_unfold row for head {h}{indentExpr p}"

meta partial def walk (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step g do walk g'

elab "vq_walk" : tactic => do
  for g in ← getUnsolvedGoals do walk g
  setGoals []

end
end IsaWitness.Forms.Kit.ViewQuiet.Walk
