/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUserLeaf
public import ArmFull
public import Lean
public meta import Lean

/-! # `source_no_user2`: `NoUser` walker with fixes and a cross-module registry (D812)

A copy of the `NoUser` source walker; every emitted theorem is still checked by the kernel.
Differences from the Kit walker:
1. a cached summary rolled back by a backtrack is dropped and reproved;
2. a failed inner proof under `<$>` is reported, not swallowed into an unreadable state lambda;
3. registry: `IsaWitness.ModelIface.Step.NoUserSum.<F>` from imported modules is reused;
4. leaf laws from `NoUserLeaf` for byte reads, `List.forM`, and early-return `sailThrow`. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Kit.Tools.NoUser
namespace IsaWitness.ModelIface.Core.Tools.NoUserFix
set_option autoImplicit false
open Lean Meta Elab Term Command

/-- A leaf that always ends `ok`: `nu_ok` with `whnfD`, closed by `rfl`. -/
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
    let remaining ← Term.withoutErrToSorry
      (Lean.Elab.Tactic.run goal.mvarId! (Lean.Elab.Tactic.evalTactic tac))
    unless remaining.isEmpty do throwError "leaf goals remain"
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry then throwError "leaf incomplete"
    return some proof
  catch _ =>
    saved.restore
    return none

meta partial def proveCore (cache : IO.Ref (Std.HashMap Name Name)) (stem : Name)
    (pred : Expr) (action : Expr)
    (known : Array (Expr × Expr)) (depth : Nat := 0) : TermElabM Expr := do
  if depth > 3000 then
    throwError
      "no-user: budget at {action.getAppFn.constName?}: {(← ppExpr action).pretty.take 600}"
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
          let result ← proveCore cache stem pred (body.instantiate1 jp)
            (known.push (jp, evidence)) (depth + 1)
          mkLetFVars #[jp,evidence] result
    else
      return ← proveCore cache stem pred (body.instantiate1 value) known (depth+1)
  let head := action.getAppFn
  let args := action.getAppArgs
  for (jp,evidence) in known do
    if head == jp then
      return mkAppN evidence args
  let e ← isE action
  -- direct leaves: `pure` by `nu_pure`/`e_pure`, applied natively to the judged type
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
  -- `liftM`/`monadLift` into an early-return block: the `ExceptT.lift` law
  if e && (head.isConstOf ``liftM || head.isConstOf ``MonadLiftT.monadLift ||
      head.isConstOf ``MonadLift.monadLift) && args.size >= 1 then
    let x := args.back!
    let saved ← saveState
    try
      let hx ← proveCore cache stem pred x known (depth+1)
      let .app (.app (.app (.const ``ExceptT _) ε') _) _ ← whnfR (← inferType action) |
        throwError "no-user: lift type shape"
      let γ := ε'.getAppArgs.back!
      return ← checkLaw pred
        (← mkAppOptM ``e_lift #[none, none, some γ, none, some x, some hx]) action "liftM"
    catch _ => saved.restore
  -- early-return block run
  if head.isConstOf ``ArmFull.SailME.run && args.size == 2 then
    let m := args[1]!
    let hm ← proveCore cache stem pred m known (depth+1)
    return ← checkLaw pred (← mkAppM ``e_run #[m, hm]) action "run"
  if head.isConstOf ``EStateM.throw && args.size == 4 then
    let err := args[3]!
    let hyp ← mkFreshExprSyntheticOpaqueMVar
      (← withLocalDeclD `u (mkConst ``ArmFull.exception) fun u => do
        mkForallFVars #[u] (← mkArrow (← mkEq err (← mkAppM ``Sail.Error.User #[u]))
          (← whnfR (mkApp pred u))))
    -- non-`.User` throw closes by `cases`; allowed `.User` throw closes by evaluation
    let tac ← `(tactic| (intro u h; cases h <;> first | rfl | trivial | decide | simp))
    let remaining ←
      try
        Term.withoutErrToSorry
          (Lean.Elab.Tactic.run hyp.mvarId! (Lean.Elab.Tactic.evalTactic tac))
      catch _ => throwError "no-user: throw outside allowed set: {← ppExpr err}"
    unless remaining.isEmpty do
      throwError "no-user: throw of architectural exception: {← ppExpr err}"
    if (← instantiateMVars hyp).hasSorry then
      throwError "no-user: throw evidence incomplete: {← ppExpr err}"
    return ← mkAppOptM ``nu_throw
      #[some pred, some args[1]!, some args[2]!, some err, some (← instantiateMVars hyp)]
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
      mkLambdaFVars parameters
        (← proveCore cache stem pred (mkAppN body parameters) known (depth + 1))
    let law := if e then ``e_int_range_loop else ``nu_int_range_loop
    return ← checkLaw pred
      (← mkAppM law #[range, body, bodyFrame, value, index, aligned]) action "loop"
  if e && head.isConstOf ``ExceptT.lift && args.size >= 1 then
    let x := args.back!
    let hx ← proveCore cache stem pred x known (depth+1)
    let .app (.app (.app (.const ``ExceptT _) ε') _) _ ← whnfR (← inferType action) |
      throwError "no-user: lift type shape"
    let γ := ε'.getAppArgs.back!
    return ← checkLaw pred
      (← mkAppOptM ``e_lift #[none, none, some γ, none, some x, some hx]) action "lift"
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
    catch ex => saved.restore; throw ex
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
  if (head.isConstOf ``ArmFull.sailWhileFuelM ||
      head.isConstOf ``ArmFull.sailUntilFuelM) && args.size >= 4 then
    let fuel := args[args.size-4]!
    let cond := args[args.size-3]!
    let init := args[args.size-2]!
    let body := args.back!
    let fnProof (f : Expr) : TermElabM Expr := do
      let .forallE n d _ bi ← whnf (← inferType f) |
        throwError "no-user: loop callback is not a function"
      withLocalDecl n bi d fun v => do
        mkLambdaFVars #[v] (← proveCore cache stem pred (mkApp f v) known (depth + 1))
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
    return ← checkLaw pred
      (← mkAppM law #[args[1]!, args[2]!, args[3]!, args[4]!, yes, no]) action "ite"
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
      if reduced != action then
        return ← mkExpectedTypeHint
          (← proveCore cache stem pred reduced known (depth + 1)) (← judgeType pred action)
      let some major := args[info.getMajorIdx]? | throwError "case: missing major"
      unless major.isFVar do
        -- Name the scrutinee, then case on the new variable.
        let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
        let (_, g) ← goal.mvarId!.generalize #[{ expr := major, xName? := some `scrutinee }]
        g.withContext do
          let target ← instantiateMVars (← g.getType)
          unless target.isAppOf ``NoUserBut || target.isAppOf ``NoUserEBut do
            throwError "case: generalize changed the target"
          let proof ← proveCore cache stem pred target.getAppArgs.back! known (depth+1)
          g.assign proof
        let result ← instantiateMVars goal
        if result.hasMVar || result.hasSorry then
          throwError "case: incomplete proof after generalize"
        return result
      let majorType ← whnf (← inferType major)
      let .const typeName _ := majorType.getAppFn | throwError "case: unknown data type"
      let .inductInfo data ← getConstInfo typeName | throwError "case: not data"
      if typeName != ``Eq && (data.isRec || data.numIndices != 0 || data.ctors.length > 256) then
        throwError
          "case: refused {typeName} rec={data.isRec} idx={data.numIndices} c={data.ctors.length}"
      let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
      for branch in ← goal.mvarId!.cases major.fvarId! do
        branch.mvarId.withContext do
          let target ← instantiateMVars (← branch.mvarId.getType)
          unless target.isAppOf ``NoUserBut || target.isAppOf ``NoUserEBut do
            throwError "case: target changed"
          let mapped := known.map fun (jp, pf) =>
            (branch.subst.apply jp, branch.subst.apply pf)
          let proof ← proveCore cache stem pred target.getAppArgs.back! mapped (depth+1)
          branch.mvarId.assign proof
      let result ← instantiateMVars goal
      if result.hasMVar || result.hasSorry then throwError "case: incomplete proof"
      return result
  if let .const name levels := head then
    if (`ArmFull.Functions).isPrefixOf name || (`IsaWitness.Std).isPrefixOf name ||
        (← Lean.Meta.isMatcher name) then
      if let .defnInfo definition ← getConstInfo name then
        -- Model function applied to all parameters: prove `∀ params, J (F params)` once.
        if (`ArmFull.Functions).isPrefixOf name && levels.isEmpty &&
            !(← Lean.Meta.isMatcher name) then
          let hit? ← match (← cache.get)[name]? with
            | some a =>
              if (← getEnv).contains a then pure (some a)
              else do cache.modify (·.erase name); pure none
            | none =>
              -- registry: a summary proved in an earlier module as `NoUserSum.<F>`
              let reg := `IsaWitness.ModelIface.Step.NoUserSum ++ name
              if (← getEnv).contains reg then do
                cache.modify (·.insert name reg); pure (some reg)
              else pure none
          if let some aux := hit? then
            let proof := mkAppN (mkConst aux) args
            if ← withTransparency .reducible <|
                isDefEq (← inferType proof) (← judgeType pred action) then
              return proof
          else
            let generic? ← forallBoundedTelescope definition.type args.size fun params _ => do
              unless params.size == args.size do return none
              let call := mkAppN (mkConst name) params
              if !(← isType call) && (← isProp (← judgeType pred call)) then
                let value := definition.value.instantiateLevelParams definition.levelParams levels
                trace[isawitness.nouser] "prove {depth} {name}"
                let proof ← mkExpectedTypeHint
                  (← proveCore cache stem pred (mkAppN value params).headBeta #[] (depth + 1))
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
        return ← mkExpectedTypeHint
          (← proveCore cache stem pred (mkAppN value args).headBeta known (depth + 1))
          (← judgeType pred action)
  -- memory primitives: proved lemmas (their only throw is `.OutOfMemoryRange`)
  for (prim, law) in [
      (``Sail.ConcurrencyInterfaceV1.PreSail.readBytes,
        ``IsaWitness.ModelIface.Core.Tools.NoUserLeaf.nu_readBytes),
      (``Sail.ConcurrencyInterfaceV1.PreSail.readByte,
        ``IsaWitness.ModelIface.Core.Tools.NoUserLeaf.nu_readByte)] do
    if head.isConstOf prim && !e then
      let goal ← mkFreshExprSyntheticOpaqueMVar (← judgeType pred action)
      let saved ← saveState
      try
        let gs ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels law)
        for g in gs do
          unless ← g.isAssigned do g.assign (← synthInstance (← g.getType))
        let pf ← instantiateMVars goal
        if pf.hasMVar then throwError "no-user: {law} left goals"
        return pf
      catch ex => saved.restore; throw ex
  -- a `sailThrow` at an early-return block type (`isE` sees `SailM (Except ..)`, not `ExceptT`)
  if head.isConstOf ``ArmFull.sailThrow && args.size == 2 && !e then
    let α ← whnfR (args.getD 0 default)
    if α.isAppOfArity ``Except 2 then
      let ε ← whnfR (α.getArg! 0)
      if ε.isAppOfArity ``Sum 2 then
        let some unfolded ← unfoldDefinition? action | throwError "no-user: sailThrow unfold"
        let hx ← mkExpectedTypeHint
          (← proveCore cache stem pred unfolded known (depth + 1)) (← judgeType pred action)
        return ← mkAppOptM ``IsaWitness.ModelIface.Core.Tools.NoUserLeaf.e_sailThrow
          #[some pred, some (ε.getArg! 1), some (α.getArg! 1), some (args.getD 1 default), some hx]
  if head.isConstOf ``List.forM && args.size == 5 && !e then
    let l := args[3]!
    let f := args[4]!
    let hf ← do
      let .forallE n d _ bi ← whnf (← inferType f) |
        throwError "no-user: forM callback is not a function"
      withLocalDecl n bi d fun v => do
        mkLambdaFVars #[v] (← proveCore cache stem pred (mkApp f v).headBeta known (depth + 1))
    return ← checkLaw pred
      (← mkAppM ``IsaWitness.ModelIface.Core.Tools.NoUserLeaf.nu_forM #[l, f, hf]) action "forM"
  if let some proof ← okLeaf pred action then return proof
  -- an `assert` is never closed by the leaf tactic: unfold it directly
  unless head.isConstOf ``ArmFull.assert ||
      head.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.assert do
    if let some proof ← leafProof (← judgeType pred action) then return proof
  if let some unfolded ← unfoldDefinition? action then
    if unfolded != action then
      return ← mkExpectedTypeHint
        (← proveCore cache stem pred unfolded known (depth + 1)) (← judgeType pred action)
  let reduced ← whnfCore action
  if reduced != action then
    return ← mkExpectedTypeHint
      (← proveCore cache stem pred reduced known (depth + 1)) (← judgeType pred action)
  throwError
    "no-user: unsupported head {head.constName?} (e={e}); action {← ppExpr action}"

meta def elaborateInput (name input : Syntax) (allowStx : Option Syntax) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let input ← elabTerm input none
    synthesizeSyntheticMVarsNoPostponing
    let input ← instantiateMVars input
    if input.hasMVar then throwError "no-user: unresolved input"
    let predTy ← mkArrow (mkConst ``ArmFull.exception) (mkSort .zero)
    let pred ← match allowStx with
      | some stx => do
        let p ← elabTermEnsuringType stx predTy
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      | none => withLocalDeclD `u (mkConst ``ArmFull.exception) fun u =>
          mkLambdaFVars #[u] (mkConst ``False)
    if pred.hasMVar then throwError "no-user: unresolved allowed-exception predicate"
    lambdaTelescope input fun args action => do
      let root := action.getAppFn.constName?.getD .anonymous
      unless (`ArmFull.Functions).isPrefixOf root || (`IsaWitness.Std).isPrefixOf root do
        throwError "no-user: expected a model action or a standard-library definition"
      let expected ← if allowStx.isSome then judgeType pred action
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

syntax (name := exceptionNoUserCmd2)
  "exception_no_user2 " ident " : " term (" allowing " term)? : command
@[command_elab exceptionNoUserCmd2]
meta def elaborateNoUser : CommandElab := fun stx => do
  match stx with
  | `(exception_no_user2 $name:ident : $input:term allowing $p:term) =>
      elaborateInput name input (some p)
  | `(exception_no_user2 $name:ident : $input:term) => elaborateInput name input none
  | _ => throwUnsupportedSyntax

/-- `source_no_user name : fun args => f args` proves `∀ args, NoUser (f args)` (or `NoUserE` for an
early-return block) by walking the actual source; same elaborator as `exception_no_user`. -/
macro "source_no_user2 " name:ident " : " input:term : command =>
  `(exception_no_user2 $name : $input)
/-- `source_no_user2 name : fun args => f args allowing P` proves `∀ args, NoUserBut P (f args)`:
every `.User` exception a run ends in satisfies `P`. -/
macro "source_no_user2 " name:ident " : " input:term " allowing " p:term : command =>
  `(exception_no_user2 $name : $input allowing $p)


end IsaWitness.ModelIface.Core.Tools.NoUserFix
