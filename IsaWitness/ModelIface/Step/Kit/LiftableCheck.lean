/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `#isaw_liftable`: liftability findings of a compiled form specification (interim, before
    `FormEffects`)

For each `FormSpec` constant, one tab-separated line
`spec  reads∉v1  writes∉v1  calls∉v1  reads∉bare  writes∉bare  calls  raises  stuck  nodes`:
* reads: `S.reads` outside `readClass` of `v1Profile` / of the empty profile
    (kernel-reduced `readsOutside`);
* writes: the union of the `setRegs` footprints outside `writeClass` / outside `userLocs`;
* calls: the call kinds met (`CallKind` constructor names); raises: `raise` leaves;
* stuck: program nodes the walk could not reduce to a `Prog` constructor or a branch point.
The walk is structural (`whnfCore` + delta), splits every `ite`/`dite`/`cond`/matcher/recursor
    without
evaluating its condition (so footprints are over-approximated), and visits each shared subterm once.
Computed, never asserted: once a form has `FormEffects`, `liftable` is the gate's decision.
-/

open Lean Meta Elab Command
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.LiftableCheck

structure Acc where
  fps : Array String := #[]
  calls : Array String := #[]
  raises : Nat := 0
  sites : Array String := #[]
  stuck : Array String := #[]
  nodes : Nat := 0
  seen : Std.HashSet Expr := {}

meta def red (e : Expr) : MetaM Expr :=
  withTransparency .all <| reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)


/-- Heads at which the stepper stops: `Prog` and `List` constructors and the branch points. -/
meta def stopHeads : List Name :=
  [``Prog.done, ``Prog.setRegs, ``Prog.bump, ``Prog.choose, ``Prog.test, ``Prog.call, ``Prog.raise,
   ``List.cons, ``List.nil, ``ite, ``dite, ``cond]

/-- Structural head normalization: `whnfCore` plus delta, never evaluating a branch condition.
    Conditions on the
free encoding fields are left for the walker to split, so the cost stays linear in the program size.
    -/
meta partial def step (e : Expr) (fuel : Nat := 2000) (stop : Name → Bool := fun _ => false) :
    MetaM Expr := do
  if fuel = 0 then throwError "step: out of fuel at {e.getAppFn}"
  let step (e : Expr) : MetaM Expr := step e (fuel - 1) stop
  let e ← whnfCore e
  if let .proj n i st := e then
    let st' ← step st
    if st' != st then
      let e' ← whnfCore (.proj n i st')
      if e' != e then return ← step e'
    return e
  let some h := e.getAppFn.constName? | return e
  if stop h || stopHeads.contains h then return e
  if (← getEnv).isConstructor h then return e
  if h == ``List.foldr && e.getAppNumArgs ≥ 5 then
    let args := e.getAppArgs
    let l ← step args[4]!
    match l.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) =>
      return ← step
          (mkAppN (mkApp2 args[2]! hd (mkAppN e.getAppFn (args[:4].toArray.push tl))) args[5:])
    | (``List.nil, _) => return ← step (mkAppN args[3]! args[5:])
    | _ => return e
  if (← isMatcher h) || (← isRecursor h) then
    -- try the iota reduction with discriminants stepped structurally
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e' => step e'
  | none => return e
where
  isRecursor (h : Name) : MetaM Bool := do
    return match (← getEnv).find? h with | some (.recInfo _) => true | _ => false

/-- The branches of a branch point, each under fresh variables, folded with `f`; `none` if `e` is
    not one. -/
meta partial def foldBranches {σ : Type} (e : Expr) (init : σ) (f : Expr → σ → MetaM σ) : MetaM
    (Option σ) := do
  let args := e.getAppArgs
  let some h := e.getAppFn.constName? | return none
  let branch (value : Expr) (tail : Array Expr) (st : σ) : MetaM σ :=
    f (mkAppN value tail).headBeta st
  let alt (minor : Expr) (params : Nat) (tail : Array Expr) (st : σ) : MetaM σ := do
    forallBoundedTelescope (← inferType minor) (some params) (whnfType := true) fun xs _ =>
      branch (mkAppN minor xs) tail st
  if h == ``ite && args.size ≥ 5 then
    let tail := args.extract 5 args.size
    return some (← branch args[4]! tail (← branch args[3]! tail init))
  if h == ``cond && args.size ≥ 4 then
    let tail := args.extract 4 args.size
    return some (← branch args[3]! tail (← branch args[2]! tail init))
  if h == ``dite && args.size ≥ 5 then
    let tail := args.extract 5 args.size
    return some (← alt args[4]! 1 tail (← alt args[3]! 1 tail init))
  if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
    let mut st := init
    for i in [:m.alts.size] do
      st ← alt m.alts[i]! m.altNumParams[i]! m.remaining st
    return some st
  match (← getEnv).find? h with
  | some (.recInfo rv) =>
    let mut st := init
    for i in [rv.numParams + rv.numMotives : rv.numParams + rv.numMotives + rv.numMinors] do
      if hi : i < args.size then
        let minor := args[i]
        st ← forallTelescopeReducing (← inferType minor) fun xs _ => branch (mkAppN minor xs) #[] st
    return some st
  | _ => return none

meta def wh (e : Expr) : MetaM Expr := step e

/-- Elements of a list literal; a branch point contributes the elements of every branch (closed over
    the branch
variables so they stay well scoped). -/
meta partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← step e
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return #[h] ++ (← listElems t)
  | (``List.nil, _) => return #[]
  | (``List.append, #[_, a, b]) => return (← listElems a) ++ (← listElems b)
  | _ =>
    let lctx ← getLCtx
    match ← foldBranches e (#[] : Array Expr) (fun b acc => do
        let es ← listElems b
        let fvs := (← getLCtx).getFVars.filter fun v => !lctx.contains v.fvarId!
        return acc ++ (← es.mapM fun x => return (← mkLambdaFVars fvs x).headBeta)) with
    | some r => return r
    | none => throwError "not a list literal: {e}"

meta def ctorName (e : Expr) : MetaM String := do
  let e ← wh e
  match e.getAppFn.constName? with
  | some n => return n.toString
  | none => return s!"?{e.getAppFn.ctorName}"

/-- Apply a continuation to a fresh variable of its domain and continue. -/
meta def withArg {α : Type} (k : Expr) (f : Expr → MetaM α) : MetaM α := do
  let kt ← inferType k
  let kt ← withTransparency .all <| whnf kt
  match kt with
  | .forallE n d _ _ => withLocalDeclD n d fun x => f (mkApp k x)
  | _ => throwError "continuation is not a function: {kt}"

meta def locStr (e : Expr) : MetaM String := do return toString (← ppExpr e)

/-- Locations of a footprint literal. -/
meta def fpLocs (fp : Expr) : MetaM (Array Expr) := do
  let r := fp
  listElems r

meta partial def walk (users : Array String) (fuel : Nat) (e : Expr) (acc : Acc) : MetaM Acc := do
  if fuel = 0 then return { acc with stuck := acc.stuck.push "fuel" }
  -- the program is a DAG (test branches share continuations): visit each subterm once
  if acc.seen.contains e then return acc
  let acc := { acc with seen := acc.seen.insert e }
  let e ← wh e
  let acc := { acc with nodes := acc.nodes + 1 }
  let walk := walk users
  match e.getAppFnArgs with
  | (``Prog.done, _) => return acc
  | (``Prog.setRegs, #[_, fp, _, k]) => do
      let mut acc := acc
      for l in (← fpLocs fp) do
        let mut b := l
        while b.isLambda do b := b.bindingBody!
        let isUser := b.isAppOf ``Loc.gpr || b.isAppOf ``Loc.z
        let mut s ← locStr l
        while s.startsWith "fun " do s := ((s.splitOn " => ").drop 1 |> " => ".intercalate)
        unless isUser || users.contains s || acc.fps.contains s do acc :=
            { acc with fps := acc.fps.push s }
      walk (fuel - 1) k acc
  | (``Prog.bump, #[_, k]) => walk (fuel - 1) k acc
  | (``Prog.skip, #[_, k]) => walk (fuel - 1) k acc
  | (``Prog.peek, #[_, _, k]) =>
      if acc.seen.contains k then return acc
      withArg k fun b => walk (fuel - 1) b { acc with seen := acc.seen.insert k }
  | (``Prog.choose, #[_, site, _, k]) =>
      let st := toString (← ppExpr (← whnf site))
      let acc := if acc.sites.contains st then acc else { acc with sites := acc.sites.push st }
      if acc.seen.contains k then return acc
      withArg k fun b => walk (fuel - 1) b { acc with seen := acc.seen.insert k }
  | (``Prog.test, #[_, t, f]) => do
      let acc ← walk (fuel - 1) t acc
      walk (fuel - 1) f acc
  | (``Prog.call, #[_, c, k]) => do
      let head ← withArg c fun cs => do
        let cs ← wh cs
        match cs.getAppFnArgs with
        | (``IsaWitness.Std.Call.mem, #[_, m]) => return ((← ctorName m).splitOn ".").getLast!
        | (``IsaWitness.Std.Call.exc, #[ex]) => return ((← ctorName ex).splitOn ".").getLast!
        | (``IsaWitness.Std.Call.defect, #[defect]) => return s!"defect {(← ppExpr (← wh defect))}"
        | (n, _) => return (n.toString.splitOn ".").getLast!
      let acc := if acc.calls.contains head then acc else { acc with calls := acc.calls.push head }
      if acc.seen.contains k then return acc
      withArg k fun b => walk (fuel - 1) b { acc with seen := acc.seen.insert k }
  | (``Prog.raise, _) => return { acc with raises := acc.raises + 1 }
  | (``List.foldr, args) =>
      -- `bumps ks p` with field-dependent sites: the bumps only advance draw counters; continue
      -- with `p`
      if args.size == 5 && args[2]!.isConstOf ``Prog.bump then walk (fuel - 1) args[3]! acc
      else return { acc with stuck := acc.stuck.push "List.foldr" }
  | (n, _) => do
      match ← foldBranches e acc (fun b a => walk (fuel - 1) b a) with
      | some a => return a
      | none => return { acc with stuck := acc.stuck.push n.toString }

meta def strs (e : Expr) : MetaM (Array String) := do
  let es ← listElems (← red e)
  es.mapM fun l => do
    let mut s ← locStr l
    while s.startsWith "fun " do s := ((s.splitOn " => ").drop 1 |> " => ".intercalate)
    return s

meta def short (x : String) : String := (x.replace "IsaWitness.Std." "").replace "ArmFull." ""
meta def joinS (xs : Array String) : String := short (", ".intercalate xs.toList)

/-- One report line: `spec  reads∉v1  writes∉v1  calls∉v1  reads∉bare  writes∉bare  calls  raises 
    stuck  nodes`. -/
meta def report (spec : Name) : MetaM String := do
  let S := mkConst spec
  let bare ← mkAppM ``LiftProfile.mk
      #[← mkListLit (mkConst ``Loc) [], ← mkListLit (mkConst ``Loc) [],
    ← mkListLit (mkConst ``CallKind) []]
  let v1 := mkConst ``v1Profile
  let rV1 ← strs (← mkAppM ``readsOutside #[v1, S])
  let rBare ← strs (← mkAppM ``readsOutside #[bare, S])
  let wV1cls ← strs (← mkAppM ``writeClass #[v1])
  let callsV1 := (← listElems (← red (mkConst ``v1Calls))).map fun c =>
      (c.constName!.toString.splitOn ".").getLast!
  let cases ← listElems (← mkAppM ``FormSpec.cases #[S])
  let fieldsTy ← withTransparency .all <| whnf (← mkAppM ``FormSpec.Fields #[S])
  let users ← strs (mkConst ``userLocs)
  let mut acc : Acc := {}
  for c in cases do
    let prog ← mkAppM ``Case.prog #[c]
    acc ← withLocalDeclD `real (mkSort (mkLevelSucc levelZero)) fun real => do
      let instTy ← mkAppM ``Sail.SailReal #[real]
      withLocalDecl `inst .instImplicit instTy fun inst =>
        withLocalDeclD `x fieldsTy fun x => walk users 400 (mkApp3 prog real inst x) acc
  -- `acc.fps` holds the written locations outside `userLocs`
  let wV1 := acc.fps.filter (!wV1cls.contains ·)
  let cV1 := acc.calls.filter (!callsV1.contains ·)
  return s!"{spec}\t{joinS rV1}\t{joinS wV1}\t{joinS cV1}\t{joinS rBare}\t" ++
      s!"{joinS acc.fps}\t{joinS acc.calls}\t{acc.raises}\t{joinS acc.stuck}\t{acc.nodes}"

/-- The generator's line: `spec  nonUserWrites  calls  choiceSites  raises  stuck`. -/
meta def effectsLine (spec : Name) : MetaM String := do
  let S := mkConst spec
  let cases ← listElems (← mkAppM ``FormSpec.cases #[S])
  let fieldsTy ← withTransparency .all <| whnf (← mkAppM ``FormSpec.Fields #[S])
  let users ← strs (mkConst ``userLocs)
  let mut acc : Acc := {}
  for c in cases do
    let prog ← mkAppM ``Case.prog #[c]
    acc ← withLocalDeclD `real (mkSort (mkLevelSucc levelZero)) fun real => do
      let instTy ← mkAppM ``Sail.SailReal #[real]
      withLocalDecl `inst .instImplicit instTy fun inst =>
        withLocalDeclD `x fieldsTy fun x => walk users 400 (mkApp3 prog real inst x) acc
  let sep := "|"
  return s!"{spec}\t{sep.intercalate acc.fps.toList}\t{sep.intercalate acc.calls.toList}\t" ++
      s!"{sep.intercalate acc.sites.toList}\t{acc.raises}\t{sep.intercalate acc.stuck.toList}"

elab "#isaw_effects " ns:ident* : command => liftTermElabM do
  for n in ns do
    let c ← realizeGlobalConstNoOverloadWithInfo n
    try
      logInfo m!"EFF\t{← effectsLine c}"
    catch e => logInfo m!"EFF\t{c}\tERROR {e.toMessageData}"

elab "#isaw_liftable " ns:ident* : command => liftTermElabM do
  for n in ns do
    let c ← realizeGlobalConstNoOverloadWithInfo n
    try
      let r ← report c
      logInfo m!"LIFT\t{r}"
    catch e => logInfo m!"LIFT\t{c}\tERROR {e.toMessageData}"

end IsaWitness.Std.UserView.LiftableCheck
