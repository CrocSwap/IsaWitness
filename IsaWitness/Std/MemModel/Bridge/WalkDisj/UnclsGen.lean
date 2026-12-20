/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Covered.Builders
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsLog
public meta import Lean
public section
/-!
# Covered generator (D2695)

A fork of the InRange generator (`InRange/Gen.lean`, D2687) for `CoveredLog`, with two additions:
* a post hook: `p >>= k` where `p` is a `CreateAccDesc*` builder is proved by `ug_bind_post`
  (`ug_bind_postE` lifted), so `a.acctype = T` is in context for `k a` (`Covered/Builders.lean`);
* access-descriptor preconditions: a side condition that fails on an `AccessDescriptor` parameter
  `d` of the function being proved adds the hypothesis `okDescb d = true` to its lemma, which is
  then proved again; call sites discharge it with the side solver.
The rest (assert rule, `inlineOK`, side solver, commands `#ug_direct*`) is as in the InRange
generator. Every term is checked by the kernel (`addDecl`); a failure fails the module.
-/
open Lean Meta Elab Command

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsDirect

meta def RL : Name := ``IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsOrGICLog

meta def leafLemmas : List (Name × Name) :=
  [(``EStateM.throw, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_throw),
   (``EStateM.tryCatch, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_tryCatch),
   (``Sail.ConcurrencyInterfaceV1.PreSail.readReg, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_readReg),
   (``Sail.ConcurrencyInterfaceV1.PreSail.writeReg,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_writeReg),
   (``Sail.ConcurrencyInterfaceV1.PreSail.occLabel, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_occ),
   (``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_chooseAt),
   (``Sail.ConcurrencyInterfaceV1.PreSail.choose, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_choose),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_memRead),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_memWrite),
   (``Sail.ConcurrencyInterfaceV1.PreSail.logEvent, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_log),
   (``ite, ``IsaWitness.Std.MemModel.Bridge.InRange.iteG),
   (``dite, ``IsaWitness.Std.MemModel.Bridge.InRange.diteG),
   (``Functor.map, ``IsaWitness.Std.MemModel.Bridge.InRange.mapG),
   (``EStateM.map, ``IsaWitness.Std.MemModel.Bridge.InRange.mapG),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.InRange.forInIntG),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.InRange.forInListG),
   (``List.forM, ``IsaWitness.Std.MemModel.Bridge.InRange.forMG),
   (``IntRange.forIn'.loop, ``IsaWitness.Std.MemModel.Bridge.InRange.intLoopG),
   (``WellFounded.Nat.fix, ``IsaWitness.Std.MemModel.Bridge.InRange.natFixG),
   (``Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch,
     ``IsaWitness.Std.MemModel.Bridge.InRange.sailTryCatchG),
   (``ArmFull.sailTryCatch, ``IsaWitness.Std.MemModel.Bridge.InRange.armTryCatchG),
   (``ArmFull.sailUntilFuelM, ``IsaWitness.Std.MemModel.Bridge.InRange.untilG),
   (``ArmFull.sailWhileFuelM, ``IsaWitness.Std.MemModel.Bridge.InRange.whileG),
   (``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run, ``IsaWitness.Std.MemModel.Bridge.InRange.runME),
   (``ArmFull.SailME.run, ``IsaWitness.Std.MemModel.Bridge.InRange.runSME),
   (``Eq.ndrec_symm, ``IsaWitness.Std.MemModel.Bridge.InRange.ndrecG)]

/-- Where callee lemmas are looked up. -/
meta def calleePfx : List Name := [`IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsGen]

/-- `t` unfolded step by step to `EStateM ε σ α`. -/
meta partial def toEStateM (t : Expr) : MetaM Expr := do
  let t ← whnfCore t
  if t.isAppOfArity ``EStateM 3 then return t
  match ← unfoldDefinition? t with
  | some t' => toEStateM t'
  | none => throwError "direct: not an EStateM computation: {t}"

meta def rl (α e : Expr) : Expr := mkApp2 (mkConst RL) α e

meta def failHead (e : Expr) : MetaM α := do
  let k := match e.getAppFn with
    | .const n _ => toString n | .fvar _ => "fvar" | .lam .. => "lam" | .letE .. => "let"
    | .mdata .. => "mdata" | .proj .. => "proj" | .mvar .. => "mvar" | _ => "other"
  throwError "direct: no rule for head {k}"

/-- The closure argument of a generic lemma, assigned before unification. -/
meta def closedArg (mv : Expr) : MetaM Bool := do
  let t ← instantiateMVars (← inferType mv)
  if t.isAppOf ``IsaWitness.Std.MemModel.Bridge.InRange.ClosedNoMem then
    isDefEq mv (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICClosed)
  else pure true

/-- `P`, `allowed` and the closure proof, as arguments of a generic lemma. -/
meta def closArgs : MetaM (Array Expr) := do
  let C := mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICClosed
  let t ← inferType C
  return #[t.appFn!.appArg!, t.appArg!, C]

/-- Probe: cone functions that are inlined at their call sites (sizes become concrete there). -/
meta def inlineOK : List Name :=
  [``ArmFull.Functions.PhysMemRead, ``ArmFull.Functions.PhysMemWrite,
   ``ArmFull.Functions.MemSingleNF_read]

/-- `M` computations that Sail code also uses directly at an `ExceptT` type. -/
meta def mThrows : List Name :=
  [``EStateM.throw, ``ArmFull.sailThrow, ``Sail.ConcurrencyInterfaceV1.PreSail.sailThrow]

/-- Heads that are never unfolded: a rule for them that does not apply is a coverage gap. -/
meta def noUnfold : List Name :=
  [``ite, ``dite, ``Bind.bind, ``Pure.pure, ``Functor.map, ``ForIn.forIn, ``ExceptT.run,
   ``ArmFull.SailME.run, ``EStateM.tryCatch]

/-- The first application of matcher `n` with `k` arguments in `e`. -/
meta def findMatcherApp (n : Name) (k : Nat) (e : Expr) : Option Expr :=
  e.find? fun x => x.isAppOf n && x.getAppNumArgs == k

/-- Leaf rules inside `ExceptT.run` (early return in Sail functions). -/
meta def runLemmas : List (Name × Name) :=
  [(``MonadExcept.throw, ``IsaWitness.Std.MemModel.Bridge.InRange.throwE),
   (``MonadExceptOf.throw, ``IsaWitness.Std.MemModel.Bridge.InRange.throwE),
   (``ArmFull.SailME.throw, ``IsaWitness.Std.MemModel.Bridge.InRange.throwSME),
   (``ExceptT.lift, ``IsaWitness.Std.MemModel.Bridge.InRange.liftE),
   (``MonadLiftT.monadLift, ``IsaWitness.Std.MemModel.Bridge.InRange.monadLiftE),
   (``MonadLift.monadLift, ``IsaWitness.Std.MemModel.Bridge.InRange.monadLiftE),
   (``liftM, ``IsaWitness.Std.MemModel.Bridge.InRange.monadLiftE),
   (``Functor.map, ``IsaWitness.Std.MemModel.Bridge.InRange.mapE),
   (``ite, ``IsaWitness.Std.MemModel.Bridge.InRange.iteE),
   (``dite, ``IsaWitness.Std.MemModel.Bridge.InRange.diteE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.InRange.forInIntE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.InRange.forInListE),
   (``IntRange.forIn'.loop, ``IsaWitness.Std.MemModel.Bridge.InRange.intLoopE),
   (``ArmFull.sailUntilFuelM, ``IsaWitness.Std.MemModel.Bridge.InRange.untilE),
   (``ArmFull.sailWhileFuelM, ``IsaWitness.Std.MemModel.Bridge.InRange.whileE)]

/-- Access-descriptor variables of the side conditions that failed in the current function. -/
meta initialize needPre : IO.Ref (Array FVarId) ← IO.mkRef #[]

/-- Failed side conditions with their context (for `#wr_explain`). -/
meta initialize sideLog : IO.Ref (Array Format) ← IO.mkRef #[]

/-- Per function: the parameter positions that carry an `okDescb _ = true` hypothesis. -/
meta initialize preTable : IO.Ref (Std.HashMap Name (Array Nat)) ← IO.mkRef {}

/-- The `Post` lemma of a builder application `p`, if `p`'s head is a `CreateAccDesc*`. -/
meta def builderPost? (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  let some n := p.getAppFn.constName? | return none
  let lem := `IsaWitness.Std.MemModel.Bridge.Covered.Builders ++ Name.mkSimple n.getString!
  unless n.getPrefix == `ArmFull.Functions && (← getEnv).contains lem do return none
  return some (mkAppN (mkConst lem) p.getAppArgs)

/-- A proof of `okDescb d = true` from the local context: a hypothesis `okDescb d' = true` or
`d'.acctype = t` (a builder post) with `d'` equal to `d` up to let-bound variables, or `d`'s
own access type when it reduces to a constant. -/
meta partial def okDescPf (d : Expr) : MetaM (Option Expr) := withConfig (fun c => { c with zetaDelta := true }) do
  let goal ← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb) d) (mkConst ``Bool.true)
  let tyOfD ← mkAppM ``ArmFull.AccessDescriptor.acctype #[d]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, l, r) := ty.eq? then
      if l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb 1 && r.isConstOf ``Bool.true then
        if ← isDefEq l.appArg! d then
          return some (← mkExpectedTypeHint decl.toExpr goal)
      if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 &&
          r.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 then
        if ← isDefEq l tyOfD then
          if let some h0 ← okDescPf r.appArg! then
            let h ← mkExpectedTypeHint decl.toExpr (← mkEq tyOfD r)
            return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb_of_acctype_eq) #[d, r.appArg!, h, h0])
      if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 then
        if ← isDefEq l tyOfD then
          let ht ← mkEqRefl (mkConst ``Bool.true)
          let okt := mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsT) r
          if ← isDefEq okt (mkConst ``Bool.true) then
            let h ← mkExpectedTypeHint decl.toExpr (← mkEq tyOfD r)
            return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb_of_acctype)
              #[d, r, h, ← mkExpectedTypeHint ht (← mkEq okt (mkConst ``Bool.true))])
  -- a descriptor whose access type is a constant
  let t ← whnf tyOfD
  if t.isConst then
    let okt := mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsT) t
    if ← isDefEq okt (mkConst ``Bool.true) then
      let h ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq tyOfD t)
      return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb_of_acctype)
        #[d, t, h, ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq okt (mkConst ``Bool.true))])
  return none

/-- The access type every normal result of a descriptor computation has, if one is found:
`d.acctype` for a descriptor `d` in scope (`pure { d with … }`), or a builder's constant.
`E`: the computation is an early-return block. -/
meta partial def findTau (E : Bool) (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  if let .letE n ty v b _ := p then
    return ← withLetDecl n ty v fun y => do
      let some τ ← findTau E (b.instantiate1 y) | return none
      if τ.containsFVar y.fvarId! then return none
      return some τ
  if p.isAppOfArity ``letFun 4 then return ← findTau E ((p.getArg! 3).beta #[p.getArg! 2])
  let p ← whnfCore p
  if p.isAppOfArity ``letFun 4 then return ← findTau E ((p.getArg! 3).beta #[p.getArg! 2])
  if !E then
    if let some pf ← builderPost? p then
      let ty ← whnfR (← inferType pf)
      let Q := ty.appArg!
      return ← withLocalDeclD `a (mkConst ``ArmFull.AccessDescriptor) fun a => do
        let some (_, _, τ) := (← whnfR (Q.beta #[a])).eq? | return none
        return some τ
  let some n := p.getAppFn.constName? | return none
  let as := p.getAppArgs
  if E && (n == ``MonadLiftT.monadLift || n == ``MonadLift.monadLift || n == ``liftM || n == ``ExceptT.lift) && !as.isEmpty then
    return ← findTau false as.back!
  if n == ``Pure.pure && as.size == 4 then
    let t ← withConfig (fun c => { c with zetaDelta := true })
      (whnfR (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) as[3]!))
    match t with
    | .proj _ 0 s => return some (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) s)
    | _ => return some t
  if n == ``Bind.bind && as.size == 6 then
    let τ0 ← if (← whnfR as[2]!).isConstOf ``ArmFull.AccessDescriptor then findTau E as[4]!
      else pure none
    return ← withLocalDeclD `a as[2]! fun a => do
      let some τ ← findTau E (as[5]!.beta #[a]) | return none
      if τ.containsFVar a.fvarId! then
        if let some t0 := τ0 then
          if τ == mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) a then return some t0
        return none
      return some τ
  if n == ``ite && as.size == 5 then
    let τ1 ← findTau E as[3]!; let τ2 ← findTau E as[4]!
    match τ1, τ2 with
    | some a, some b =>
      if ← isDefEq a b then return some a
      return some (mkAppN (mkConst ``ite [Level.one])
        #[mkConst ``ArmFull.AccessType, as[1]!, as[2]!, a, b])
    | some a, none => return some a
    | none, some b => return some b
    | none, none => return none
  return none

/-- A proof of `Post p (fun a => a.acctype = τ)` (`PostE` when `E`, with exception type `ε`). -/
meta partial def postWith (E : Bool) (ε τ p : Expr) : MetaM (Option Expr) := do
  let desc := mkConst ``ArmFull.AccessDescriptor
  let accOf := fun (y : Expr) => mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) y
  let Q ← withLocalDeclD `a desc fun a => do mkLambdaFVars #[a] (← mkEq (accOf a) τ)
  let p := p.consumeMData
  if let .letE n ty v b _ := p then
    return ← withLetDecl n ty v fun y => do
      let some pf ← postWith E ε τ (b.instantiate1 y) | return none
      return some (← mkLetFVars #[y] pf)
  if p.isAppOfArity ``letFun 4 then return ← postWith E ε τ ((p.getArg! 3).beta #[p.getArg! 2])
  let p ← whnfCore p
  if p.isAppOfArity ``letFun 4 then return ← postWith E ε τ ((p.getArg! 3).beta #[p.getArg! 2])
  if !E then
    if let some pf ← builderPost? p then
      let want := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.Post [] ) #[desc, p, Q]
      if ← isDefEq (← inferType pf) want then return some pf
      return none
  let some n := p.getAppFn.constName? | return none
  let as := p.getAppArgs
  if n == ``Pure.pure && as.size == 4 then
    let y := as[3]!
    let mut h? : Option Expr := none
    if ← withConfig (fun c => { c with zetaDelta := true }) (isDefEq (accOf y) τ) then
      h? := some (← mkExpectedTypeHint (← mkEqRefl (accOf y)) (← mkEq (accOf y) τ))
    else
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if let some (_, l, r) := (← instantiateMVars decl.type).eq? then
          if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 then
            if (← withConfig (fun c => { c with zetaDelta := true }) (isDefEq l (accOf y))) &&
                (← isDefEq r τ) then
              h? := some (← mkExpectedTypeHint decl.toExpr (← mkEq (accOf y) τ))
              break
    let some h := h? | return none
    return some (if E then mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.postE_pure) #[ε, desc, Q, y, h]
      else mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.post_pure) #[desc, Q, y, h])
  if n == ``Bind.bind && as.size == 6 && (← whnfR as[2]!).isConstOf ``ArmFull.AccessDescriptor then
    if let some τ0 ← findTau E as[4]! then
      if let some hq ← postWith E ε τ0 as[4]! then
        let R ← withLocalDeclD `a desc fun a => do mkLambdaFVars #[a] (← mkEq (accOf a) τ0)
        let hk? ← withLocalDeclD `a desc fun a => do
          withLocalDeclD `h (R.beta #[a]) fun h => do
            let some pf ← postWith E ε τ (as[5]!.beta #[a]) | return none
            return some (← mkLambdaFVars #[a, h] pf)
        if let some hk := hk? then
          return some (if E then mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.postE_bind)
              #[ε, desc, desc, R, Q, as[4]!, as[5]!, hq, hk]
            else mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.post_bind) #[desc, desc, R, Q, as[4]!, as[5]!, hq, hk])
  if n == ``Bind.bind && as.size == 6 then
    let k := as[5]!
    let some hk ← withLocalDeclD `a as[2]! (fun a => do
        let some pf ← postWith E ε τ (k.beta #[a]) | return none
        return some (← mkLambdaFVars #[a] pf)) | return none
    return some (if E then mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.postE_bind_forget)
        #[ε, as[2]!, desc, Q, as[4]!, k, hk]
      else mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.post_bind_forget) #[as[2]!, desc, Q, as[4]!, k, hk])
  if n == ``ite && as.size == 5 && τ.isAppOfArity ``ite 5 then
    if ← isDefEq (τ.getArg! 1) as[1]! then
      let some h1 ← postWith E ε (τ.getArg! 3) as[3]! | return none
      let some h2 ← postWith E ε (τ.getArg! 4) as[4]! | return none
      return some (if E then mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.postE_ite_tau)
          #[ε, τ.getArg! 3, τ.getArg! 4, as[1]!, as[2]!, as[3]!, as[4]!, h1, h2]
        else mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.post_ite_tau)
          #[τ.getArg! 3, τ.getArg! 4, as[1]!, as[2]!, as[3]!, as[4]!, h1, h2])
  if n == ``ite && as.size == 5 then
    let some h1 ← postWith E ε τ as[3]! | return none
    let some h2 ← postWith E ε τ as[4]! | return none
    return some (mkAppN (mkConst (if E then ``IsaWitness.Std.MemModel.Bridge.Covered.postE_ite else ``IsaWitness.Std.MemModel.Bridge.Covered.post_ite))
      ((if E then #[ε] else #[]) ++ #[desc, Q, as[1]!, as[2]!, as[3]!, as[4]!, h1, h2]))
  -- a branch that only throws
  if E then
    if (n == ``MonadLiftT.monadLift || n == ``MonadLift.monadLift || n == ``liftM || n == ``ExceptT.lift) && !as.isEmpty then
      if let some hp ← postWith false (mkConst ``Unit) τ as.back! then
        let pf := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.postE_monadLift) #[ε, desc, Q, as.back!, hp]
        let want := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.PostE) #[ε, desc, p, Q]
        if ← isDefEq (← inferType pf) want then return some pf
    if n == ``MonadExcept.throw || n == ``MonadExceptOf.throw || n == ``ArmFull.SailME.throw then
      let pf := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.postE_throw) #[ε, desc, Q, as.back!]
      let want := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.PostE) #[ε, desc, p, Q]
      if ← isDefEq (← inferType pf) want then return some pf
      return none
  else
    if let some p' ← whnfUntil p ``EStateM.throw then
      if p'.getAppNumArgs == 4 then
        return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.Covered.post_throw) #[desc, Q, p'.getArg! 3])
  return none

/-- `(τ, Post p (fun a => a.acctype = τ))`. -/
meta def postPf (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some τ ← findTau false p | return none
  let some pf ← postWith false (mkConst ``Unit) τ p | return none
  return some (τ, pf)

/-- `(τ, PostE x (fun a => a.acctype = τ))` for an early-return block `x`. -/
meta def postPfE (ε x : Expr) : MetaM (Option (Expr × Expr)) := do
  let some τ ← findTau true x | return none
  let some pf ← postWith true ε τ x | return none
  return some (τ, pf)

/-- `covb (memWrite … (AccessDescriptor_to_Access_kind d) (some v) …) = true` by `okDescPf d`. -/
meta def covbPf (body : Expr) : MetaM (Option Expr) := do
  let lhs := body.appFn!.appArg!
  unless lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb 1 do return none
  for lem in [``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb_read_of_unclsDescb,
              ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb_write_of_unclsDescb] do
    let g ← mkFreshExprMVar body
    let gs? ← try some <$> g.mvarId!.apply (← mkConstWithFreshMVarLevels lem) catch _ => pure none
    if let some gs := gs? then
      let mut ok := true
      for m in gs do
        if ← m.isAssigned then continue
        let ty ← instantiateMVars (← m.getType)
        let some (_, l, _) := ty.eq? | ok := false; break
        unless l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb 1 do ok := false; break
        let some pf ← okDescPf l.appArg! | ok := false; break
        m.assign pf
      if ok then
        let pf ← instantiateMVars g
        unless pf.hasExprMVar do return some pf
  let bodyZ ← Lean.Meta.withTransparency .reducible <| Lean.Meta.zetaReduce body
  if bodyZ.find? (·.isConstOf ``ArmFull.Functions.GIC_BASE) |>.isSome then
   for lem in [``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb_read_of_gic,
               ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb_write_of_gic] do
    let g ← mkFreshExprMVar body
    let gs? ← try some <$> g.mvarId!.apply (← mkConstWithFreshMVarLevels lem) catch _ => pure none
    if let some gs := gs? then
      let mut ok := true
      for m in gs do
        if ← m.isAssigned then continue
        let solved ← try
          let ty ← Lean.Meta.withTransparency .default <| Lean.Meta.zetaReduce (← instantiateMVars (← m.getType))
          let m' ← mkFreshExprMVar ty
          let gs2 ← m'.mvarId!.apply (← mkConstWithFreshMVarLevels ``IsaWitness.Std.MemModel.Bridge.WalkDisj.gic_pa_shift)
          if gs2.isEmpty then m.assign (← instantiateMVars m'); pure true else pure false
        catch _ => pure false
        unless solved do ok := false; break
      if ok then
        let pf ← instantiateMVars g
        unless pf.hasExprMVar do return some pf
  return none

/-- An `Eq` side condition: `rfl` when defeq, else a small tactic using the assert
hypotheses in context. -/
meta def sideEq (body : Expr) : MetaM Expr := do
  let lhs := body.appFn!.appArg!; let rhs := body.appArg!
  if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  if let some pf ← covbPf body then return pf
  if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb 1 && rhs.isConstOf ``Bool.true then
    if let some pf ← okDescPf lhs.appArg! then return pf
  let g ← mkFreshExprMVar body
  try
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry do
      Lean.Elab.Tactic.run g.mvarId! <| Lean.Elab.Tactic.withoutRecover do
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          first
          | assumption
          | (simp (config := { zetaDelta := true }) only [
              IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb, Bool.or_eq_true, beq_iff_eq,
              ArmFull.Functions.AccessDescriptor_to_Access_kind,
              IsaWitness.Std.MemModel.Bridge.Thread.armCls, Option.isSome_some,
              Bool.true_or, Bool.or_true, *] at *)
          | (simp (config := { zetaDelta := true }) [
              IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb,
              IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsOrGICb,
              ArmFull.Functions.AccessDescriptor_to_Access_kind,
              IsaWitness.Std.MemModel.Bridge.Thread.armCls, *] at *)
          | (simp (config := { zetaDelta := true }) only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq,
              Sail.Int.toNatChecked, Sail.BitVec.length,
              show ∀ a b : Int, a.ediv b = a / b from fun _ _ => rfl] at *
             repeat' split
             all_goals omega)))
    if gs.isEmpty then
      let pf ← instantiateMVars g
      unless pf.hasSorry do return pf
  catch _ => pure ()
  -- record the access-descriptor variables of a failed side condition (precondition inference)
  -- (following let-bound variables to their values)
  let mut todo := (collectFVars {} body).fvarIds.toList
  let mut seen : Array FVarId := #[]
  while !todo.isEmpty do
    let fv := todo.head!; todo := todo.tail!
    if seen.contains fv then continue
    seen := seen.push fv
    let some decl := (← getLCtx).find? fv | continue
    if let some v := decl.value? then
      todo := todo ++ (collectFVars {} (← instantiateMVars v)).fvarIds.toList
    if (← whnfR decl.type).isConstOf ``ArmFull.AccessDescriptor then
      needPre.modify (·.push fv)
      -- a post hypothesis `fv.acctype = d0.acctype` passes the need on to `d0`
      for h in ← getLCtx do
        if let some (_, l, r) := (← instantiateMVars h.type).eq? then
          if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 && l.appArg! == .fvar fv &&
              r.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 then
            todo := todo ++ (collectFVars {} r.appArg!).fvarIds.toList
  if (← sideLog.get).size < 20 then
    sideLog.modify (·.push (← Meta.ppGoal g.mvarId!))
  mkEqRefl lhs

/-- Probe: `ArmFull.assert c msg` (or its `PreSail` form) at the head of `e`, possibly lifted. -/
meta def hasAssert (e : Expr) : Bool :=
  (e.find? fun x => x.isAppOf ``ArmFull.assert || x.isAppOf ``Sail.ConcurrencyInterfaceV1.PreSail.assert).isSome

/-- The proofs built for the current function. -/
meta initialize buildCache : IO.Ref (Std.HashMap (Expr × Expr) Expr) ← IO.mkRef {}

mutual
/-- A proof of a rule's hypothesis `∀ xs, CoveredLog q` (or `soloEvent e = true`). -/
meta partial def solve (T : Expr) : MetaM Expr := do
  forallTelescope T fun xs body => do
    let body ← whnfR body
    let pf ←
      if body.isAppOfArity RL 2 then build body.appArg! body.appFn!.appArg!
      else if body.isAppOf ``Eq then sideEq body
      else if body.isAppOf ``IsaWitness.Std.MemModel.Bridge.Covered.Post then
        let pf ← match ← builderPost? (body.getArg! 1) with
          | some pf => pure pf
          | none => match ← postPf (body.getArg! 1) with
            | some (_, pf) => pure pf
            | none => throwError "direct: no post for {body}"
        unless ← isDefEq (← inferType pf) body do throwError "direct: post mismatch {body}"
        pure pf
      else throwError "direct: unexpected subgoal {body}"
    mkLambdaFVars xs pf

/-- Apply lemma `lem` to the goal `CoveredLog α t`; solve its remaining hypotheses. -/
meta partial def applyLem (lem : Name) (t α : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (mvs, _, concl) ← forallMetaTelescope (← inferType c)
  let ok ← tryCatchRuntimeEx
    (try
      let mut ok := true
      for mv in mvs do
        unless ← closedArg mv do ok := false
      pure (ok && (← isDefEq concl (rl α t)))
    catch _ => pure false)
    (fun ex => throwError m!"in {lem} at {t.getAppFn}: {ex.toMessageData}")
  unless ok do return none
  for mv in mvs do
    let ty ← instantiateMVars (← mv.mvarId!.getType)
    if ty.isAppOf ``IsaWitness.Std.MemModel.Bridge.Covered.Post then
      unless ← mv.mvarId!.isAssigned do mv.mvarId!.assign (← solve ty)
  for mv in mvs do
    let mid := mv.mvarId!
    unless ← mid.isAssigned do
      mid.assign (← solve (← instantiateMVars (← mid.getType)))
  instantiateMVars (mkAppN c mvs)

/-- `fun a => proof of CoveredLog β (k (f a))`, for `f : γ → _`. -/
meta partial def buildFun (f γ β : Expr) (k : Expr → Expr) : MetaM Expr := do
  -- a continuation that ignores its argument: build its body once, closed (no instantiate or
  -- abstract per step, which is quadratic on the long bind chains of the reset functions)
  if let .lam nm _ body bi := f then
    if !body.hasLooseBVars then
      return .lam nm γ (← build (k body) β) bi
  withLocalDeclD `a γ fun a => do mkLambdaFVars #[a] (← build (k (f.beta #[a])) β)

/-- A proof of `CoveredLog α t`, memoized: Sail bodies share subterms (a DAG), and walking them
as trees is exponential on the reset functions. A key holds the free variables it needs, so a
hit is in scope. -/
meta partial def build (t α : Expr) : MetaM Expr := do
  if let some pf := (← buildCache.get).get? (t, α) then return pf
  let pf ← buildCore t α
  buildCache.modify (·.insert (t, α) pf)
  return pf

/-- `build` without the cache. -/
meta partial def buildCore (t α : Expr) : MetaM Expr := do
  let t := t.consumeMData
  if let .letE n ty v b _ := t then
    return ← tryCatchRuntimeEx (buildLet n ty v b α)
      (fun ex => throwError m!"[let {n}] {ex.toMessageData}")
  if let .app (.lam n ty b _) v := t then return ← buildLet n ty v b α
  let t ← whnfCore t
  if t.isAppOfArity ``ExceptT.run 4 then return ← buildRun t α
  if t.getAppFn.isFVar then
    if let some pf ← fromLocal t then return pf
  let some n := t.getAppFn.constName? | failHead t
  if n == ``Bind.bind && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    if (as[4]!.consumeMData.isAppOf ``ArmFull.assert ||
        as[4]!.consumeMData.isAppOf ``Sail.ConcurrencyInterfaceV1.PreSail.assert) then
      let saved ← buildCache.get
      let r ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.wr_assert_bind t α
      buildCache.set saved
      if let some pf := r then return pf
    if (← builderPost? as[4]!).isSome then
      let saved ← buildCache.get
      let r ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_bind_post t α
      buildCache.set saved
      if let some pf := r then return pf
    if (← whnfR as[2]!).isConstOf ``ArmFull.AccessDescriptor then
      if let some (τ, hpost) ← postPf as[4]! then
        let saved ← buildCache.get
        let Q ← withLocalDeclD `a as[2]! fun a => do
          mkLambdaFVars #[a] (← mkEq (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) a) τ)
        let hp ← build as[4]! as[2]!
        let hk ← withLocalDeclD `a as[2]! fun a => do
          withLocalDeclD `h (Q.beta #[a]) fun h => do
            mkLambdaFVars #[a, h] (← build (as[5]!.beta #[a]) as[3]!)
        buildCache.set saved
        return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_bind_post)
          #[as[2]!, as[3]!, as[4]!, as[5]!, Q, hpost, hp, hk]
      if (← sideLog.get).size < 20 then
        sideLog.modify (·.push (f!"[post none] " ++ (← ppExpr as[4]!)))
    let hp ← build as[4]! as[2]!
    let hf ← buildFun as[5]! as[2]! as[3]! id
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_bind)
      #[as[2]!, as[3]!, as[4]!, as[5]!, hp, hf]
  if (n == ``Functor.map || n == ``EStateM.map) && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    let hp ← build as[5]! as[2]!
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.InRange.mapG)
      ((← closArgs) ++ #[as[2]!, as[3]!, as[4]!, as[5]!, hp])
  if n == ``Pure.pure && t.getAppNumArgs == 4 then
    return mkApp2 (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_pure) α t.appArg!
  if let some pf ← buildDirect n t α then return pf
  for p in calleePfx do
    if let some ci := (← getEnv).find? (p ++ n) then
      if t.getAppNumArgs == (← forallTelescope ci.type fun xs _ => pure xs.size) then
        return mkAppN (mkConst (p ++ n) t.getAppFn.constLevels!) t.getAppArgs
  for (h, lem) in leafLemmas do
    if h == n then
      if let some pf ← applyLem lem t α then return pf
  for p in calleePfx do
    if (← getEnv).contains (p ++ n) then
      if let some pf ← applyLem (p ++ n) t α then return pf
  buildSplitting t α id

/-- `let x := v; b` (Sail's join points are lets of functions): kept as a let, so a join point
used by several branches is proved once, as the local hypothesis `hx : ∀ ys, CoveredLog β (x ys)`
that `fromLocal` applies; substituting it instead is exponential on the reset functions. -/
meta partial def buildLet (n : Name) (ty v b α : Expr) : MetaM Expr := do
  withLetDecl n ty v fun x => do
    let body := b.instantiate1 x
    let jp? ← forallTelescope ty fun ys r => do
      try
        let β := (← toEStateM r).appArg!
        let hty ← mkForallFVars ys (rl β (mkAppN x ys))
        let hpf ← mkLambdaFVars ys (← build (mkAppN v ys).headBeta β)
        pure (some (hty, hpf))
      catch _ => pure none
    let jp? ← pure jp?
    match jp? with
    | some (hty, hpf) =>
      withLetDecl (n.appendAfter "_rl") hty hpf fun h => do
        mkLetFVars #[x, h] (← build body α)
    | none => mkLetFVars #[x] (← build body α)

/-- A local hypothesis `ih : ∀ ys, CoveredLog β (h ys)` for `t = h as` (the recursive call of
well-founded recursion). -/
meta partial def fromLocal (t : Expr) : MetaM (Option Expr) := do
  let h := t.getAppFn; let as := t.getAppArgs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ok ← forallTelescope d.type fun ys body => do
      let body ← whnfR (← instantiateMVars body).headBeta
      if !body.isAppOfArity RL 2 then return false
      let u := body.appArg!
      return u.getAppFn == h && u.getAppArgs == ys && ys.size == as.size
    if ok then return some (mkAppN d.toExpr as)
  return none

/-- Rules built from the arguments of `t`, without unification. -/
meta partial def buildDirect (n : Name) (t α : Expr) : MetaM (Option Expr) := do
  let as := t.getAppArgs; let k := as.size
  let c := fun (l : Name) => mkConst (`IsaWitness.Std.MemModel.Bridge.InRange ++ l)
  let cv := fun (l : Name) => mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj ++ l)
  if n == ``Sail.ConcurrencyInterfaceV1.PreSail.readReg && k == 6 then
    return some (mkApp2 (cv `ug_readReg) as[2]! as[5]!)
  if n == ``ArmFull.readReg && k == 2 then
    return some (mkApp2 (cv `ug_readReg) as[0]! as[1]!)
  if n == ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg && k == 7 then
    return some (mkApp3 (cv `ug_writeReg) as[2]! as[5]! as[6]!)
  if n == ``ArmFull.writeReg && k == 3 then
    return some (mkApp3 (cv `ug_writeReg) as[0]! as[1]! as[2]!)
  if n == ``EStateM.throw && k == 4 then
    return some (mkApp2 (cv `ug_throw) α as[3]!)
  if n == ``ite && k == 5 then
    let hp ← build as[3]! α; let hq ← build as[4]! α
    return some (mkAppN (c `iteG)
      ((← closArgs) ++ #[α, as[1]!, as[2]!, as[3]!, as[4]!, hp, hq]))
  if n == ``dite && k == 5 then
    let hp ← buildFun as[3]! as[1]! α id
    let hq ← buildFun as[4]! (mkNot as[1]!) α id
    return some (mkAppN (c `diteG)
      ((← closArgs) ++ #[α, as[1]!, as[2]!, as[3]!, as[4]!, hp, hq]))
  return none

/-- Matchers, recursors and unfolding, for the target `wrap t`. -/
meta partial def buildSplitting (t α : Expr) (wrap : Expr → Expr) : MetaM Expr := do
  let some n := t.getAppFn.constName? | failHead t
  if let some info ← getMatcherInfo? n then
    return ← (if info.overlaps.isEmpty then buildMatch n info t α wrap
      else buildSplit n info t α wrap)
  if let .recInfo ri ← getConstInfo n then
    return ← buildRec ri t α wrap
  if noUnfold.contains n then throwError "direct: no rule applies to {n}"
  if n.getPrefix == `ArmFull.Functions && !n.isInternal && !(n.toString.endsWith "_unary")
      && !(inlineOK.contains n) then
    throwError "direct: callee {n} not proved"
  if let some t' ← unfoldDefinition? t then
    let t'' ← whnfCore t'
    if t''.getAppFn.isLambda || t''.getAppFn.isFVar then
      throwError "direct: unfolding {n} gives a raw state function"
    return ← tryCatchRuntimeEx (build (wrap t') α)
      (fun ex => throwError m!"{n} > {ex.toMessageData}")
  failHead t

/-- `CoveredLog α (ExceptT.run x)`: the rules of the `ExceptT` layer, by the head of `x`. -/
meta partial def buildRun (t α : Expr) : MetaM Expr := do
  let run := t.getAppFn; let ta := t.getAppArgs
  let ε := ta[0]!; let m := ta[1]!
  let x ← whnfCore ta[3]!
  let wrap := fun (y : Expr) => mkAppN run #[ε, m, ta[2]!, y]
  let some n := x.getAppFn.constName? | failHead x
  if n == ``Bind.bind && x.getAppNumArgs == 6 then
    let as := x.getAppArgs
    if hasAssert as[4]! && as[4]!.getAppNumArgs ≤ 8 then
      let saved ← buildCache.get
      let r ← try applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.wr_assert_bindE t α
        catch ex => do logInfo m!"assertE hook threw: {(← ex.toMessageData.toString).take 600}"; pure none
      buildCache.set saved
      if let some pf := r then return pf
    if (← whnfR as[2]!).isConstOf ``ArmFull.AccessDescriptor then
      let saved ← buildCache.get
      let r ← try applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_bind_postE t α
        catch _ => pure none
      buildCache.set saved
      if let some pf := r then return pf
      if let some (τ, hpost) ← postPfE ε as[4]! then
        let saved ← buildCache.get
        let desc := mkConst ``ArmFull.AccessDescriptor
        let Q ← withLocalDeclD `a desc fun a => do
          mkLambdaFVars #[a] (← mkEq (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) a) τ)
        let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
        let runOf := fun (γ y : Expr) => mkAppN run #[ε, m, γ, y]
        let hx ← build (runOf as[2]! as[4]!) (exc as[2]!)
        let hf ← withLocalDeclD `a desc fun a => do
          withLocalDeclD `h (Q.beta #[a]) fun h => do
            mkLambdaFVars #[a, h] (← build (runOf as[3]! (as[5]!.beta #[a])) (exc as[3]!))
        buildCache.set saved
        return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.ug_bind_postE)
          #[ε, as[2]!, as[3]!, as[4]!, as[5]!, Q, hpost, hx, hf]
      if (← sideLog.get).size < 20 then
        sideLog.modify (·.push (f!"[postE none] " ++ (← ppExpr as[4]!)))
    let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
    let runOf := fun (γ y : Expr) => mkAppN run #[ε, m, γ, y]
    let hp ← build (runOf as[2]! as[4]!) (exc as[2]!)
    let hf ← buildFun as[5]! as[2]! (exc as[3]!) (runOf as[3]!)
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.InRange.bindE)
      ((← closArgs) ++ #[ε, as[2]!, as[3]!, as[4]!, as[5]!, hp, hf])
  if n == ``Pure.pure && x.getAppNumArgs == 4 then
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.InRange.pureE)
      ((← closArgs) ++ #[ε, ta[2]!, x.appArg!])
  let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
  let runOf := fun (y : Expr) => mkAppN run #[ε, m, ta[2]!, y]
  let xa := x.getAppArgs
  if n == ``ite && xa.size == 5 then
    let hp ← build (runOf xa[3]!) (exc ta[2]!); let hq ← build (runOf xa[4]!) (exc ta[2]!)
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.InRange.iteE)
      ((← closArgs) ++ #[ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq])
  if n == ``dite && xa.size == 5 then
    let hp ← buildFun xa[3]! xa[1]! (exc ta[2]!) runOf
    let hq ← buildFun xa[4]! (mkNot xa[1]!) (exc ta[2]!) runOf
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.InRange.diteE)
      ((← closArgs) ++ #[ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq])
  let t := wrap x
  for (h, lem) in runLemmas do
    if h == n then
      if let some pf ← applyLem lem t α then return pf
  -- an `M` computation used as an `ExceptT` one (`ExceptT ε M β` unfolds to `M (Except ε β)`)
  if mThrows.contains n then return ← build x α
  buildSplitting x α wrap

/-- Matcher without overlapping patterns: the matcher itself at motive
`fun ds => CoveredLog α (wrap (matcher params motive ds alts))`, applied to the alternatives'
proofs. -/
meta partial def buildMatch (n : Name) (info : MatcherInfo) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  let args := e.getAppArgs
  let np := info.numParams; let nd := info.numDiscrs; let na := info.numAlts
  unless args.size ≥ np + 1 + nd + na do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let discrs := args[np+1:np+1+nd].toArray; let alts := args[np+1+nd:np+1+nd+na].toArray
  let extra := args[np+1+nd+na:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let lvls := e.getAppFn.constLevels!
  let lvls' := match info.uElimPos? with | some i => lvls.set i Level.zero | none => lvls
  -- access-type hypotheses that mention a discriminant variable are generalized with it, so a
  -- case sees them at its pattern (as `match h : x with` would)
  let dfv := discrs.filter (·.isFVar)
  let mut gens : Array Expr := #[]
  if !dfv.isEmpty then
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if let some (_, l, _) := ty.eq? then
        if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 &&
            dfv.any (fun x => ty.containsFVar x.fvarId!) then
          gens := gens.push decl.toExpr
  let gTys ← gens.mapM fun g => do instantiateMVars (← inferType g)
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    let mut body := rl α (wrap' (mkAppN (mkConst n lvls) (params ++ #[motive] ++ ds ++ alts)))
    for gTy in gTys.reverse do
      body := mkForall `hg .default (gTy.replaceFVars discrs ds) body
    mkLambdaFVars ds body
  let mApp := mkAppN (mkConst n lvls') (params ++ #[motive'] ++ discrs)
  let altTys ← forallBoundedTelescope (← inferType mApp) na fun hs _ => hs.mapM inferType
  let mut pfs := #[]
  for i in [0:na] do
    pfs := pfs.push (← forallBoundedTelescope altTys[i]! (info.altNumParams[i]!) fun fs body0 => do
      forallBoundedTelescope (← whnfCore body0) gens.size fun hgs _ => do
        mkLambdaFVars (fs ++ hgs) (← build (wrap' (mkAppN alts[i]! fs).headBeta) α))
  return mkAppN (mkAppN mApp pfs) gens

/-- A recursor of a non-recursive type (`Bool.rec`, `casesOn` after unfolding), as a matcher. -/
meta partial def buildRec (ri : RecursorVal) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  unless ri.numMotives == 1 do failHead e
  let args := e.getAppArgs
  let np := ri.numParams; let nm := ri.numMinors; let ni := ri.numIndices
  unless args.size ≥ np + 1 + nm + ni + 1 do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let minors := args[np+1:np+1+nm].toArray
  let rest := args[np+1+nm:np+nm+ni+2].toArray; let extra := args[np+nm+ni+2:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let lvls := e.getAppFn.constLevels!
  let nInd := (← getConstInfoInduct ri.getMajorInduct).levelParams.length
  let lvls' := if ri.levelParams.length > nInd then lvls.set 0 Level.zero else lvls
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    mkLambdaFVars ds (rl α (wrap' (mkAppN e.getAppFn (params ++ #[motive] ++ minors ++ ds))))
  let rApp := mkAppN (mkConst ri.name lvls') (params ++ #[motive'])
  let minTys ← forallBoundedTelescope (← inferType rApp) nm fun hs _ => hs.mapM inferType
  let mut pfs := #[]
  for i in [0:nm] do
    pfs := pfs.push (← forallTelescope minTys[i]! fun fs _ => do
      mkLambdaFVars fs (← build (wrap' (mkAppN minors[i]! fs).headBeta) α))
  return mkAppN rApp (pfs ++ rest)

/-- Matcher with overlapping patterns (literals with a catch-all): its splitter at the same
motive; in each case the equation lemma rewrites the matcher to the alternative. -/
meta partial def buildSplit (n : Name) (info : MatcherInfo) (e α : Expr) (wrap : Expr → Expr) :
    MetaM Expr := do
  let args := e.getAppArgs
  let np := info.numParams; let nd := info.numDiscrs; let na := info.numAlts
  unless args.size ≥ np + 1 + nd + na do failHead e
  let params := args[:np].toArray; let motive := args[np]!
  let discrs := args[np+1:np+1+nd].toArray; let alts := args[np+1+nd:np+1+nd+na].toArray
  let extra := args[np+1+nd+na:].toArray
  let wrap' := fun (y : Expr) => wrap (mkAppN y extra)
  let eqns ← Match.getEquationsFor n
  let lvls := e.getAppFn.constLevels!
  let lvls' := match info.uElimPos? with | some i => lvls.set i Level.zero | none => lvls
  let mk := fun (ds : Array Expr) => mkAppN (mkConst n lvls) (params ++ #[motive] ++ ds ++ alts)
  -- access-type hypotheses that mention a discriminant variable are generalized with it, so a
  -- case sees them at its pattern (as `match h : x with` would)
  let dfv := discrs.filter (·.isFVar)
  let mut gens : Array Expr := #[]
  if !dfv.isEmpty then
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if let some (_, l, _) := ty.eq? then
        if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 &&
            dfv.any (fun x => ty.containsFVar x.fvarId!) then
          gens := gens.push decl.toExpr
  let gTys ← gens.mapM inferType
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    let mut body := rl α (wrap' (mk ds))
    for gTy in gTys.reverse do
      body := mkForall `hg .default ((← instantiateMVars gTy).replaceFVars discrs ds) body
    mkLambdaFVars ds body
  let sApp := mkAppN (mkConst eqns.splitterName lvls') (params ++ #[motive'] ++ discrs)
  let altTys ← forallBoundedTelescope (← inferType sApp) na fun hs _ => hs.mapM inferType
  let lam ← withLocalDeclD `y (← inferType e) fun y => do
    mkLambdaFVars #[y] (rl α (wrap (mkAppN y extra)))
  let mut pfs := #[]
  for i in [0:na] do
    pfs := pfs.push (← forallTelescope altTys[i]! fun fs0 body0 => do
     forallBoundedTelescope (← whnfCore body0) gens.size fun hgs body => do
      let fs := fs0 ++ hgs
      -- the matcher at this case's patterns, from `motive' pats`
      let tgt ← whnfCore body
      let some lhs := findMatcherApp n (np + 1 + nd + na) tgt
        | throwError "direct: no matcher in case {i} of {n}"
      let c ← mkConstWithFreshMVarLevels eqns.eqnNames[i]!
      let (mvs, _, eqTy) ← forallMetaTelescope (← inferType c)
      let some (_, l, r) := eqTy.eq? | throwError "direct: equation {eqns.eqnNames[i]!}"
      unless l.getAppNumArgs == lhs.getAppNumArgs do throwError "direct: equation arity {n}"
      for lv in l.getAppFn.constLevels!, lw in lhs.getAppFn.constLevels! do
        discard <| isLevelDefEq lv lw
      for j in [0:l.getAppNumArgs] do
        let a := l.getArg! j; let b := lhs.getArg! j
        let free ← if a.isMVar then (fun x => !x) <$> a.mvarId!.isAssigned else pure false
        if free then a.mvarId!.assign b
        else
          let ok ← tryCatchRuntimeEx (isDefEq a b)
            (fun ex => throwError m!"in equation lhs {n} arg {j}: {ex.toMessageData}")
          unless ok do throwError "direct: equation lhs {n} arg {j}"
      for mv in mvs do
        unless ← mv.mvarId!.isAssigned do
          let ty ← instantiateMVars (← inferType mv)
          let some h ← fs.findM? (fun f => do
              tryCatchRuntimeEx (isDefEq (← inferType f) ty)
                (fun ex => throwError m!"in equation hyp {n}: {ex.toMessageData}"))
            | throwError "direct: equation hypothesis {eqns.eqnNames[i]!}"
          mv.mvarId!.assign h
      let pf ← build (wrap' (← instantiateMVars r)).headBeta α
      let eq ← instantiateMVars (mkAppN c mvs)
      mkLambdaFVars fs (← mkEqMPR (← mkCongrArg lam eq) pf))
  return mkAppN (mkAppN sApp pfs) gens
end

/-- `∀ xs, (okDescb xs[i] = true)… → CoveredLog α (f xs)` and its proof term, built for `f`,
with the hypotheses at the positions `pre`. Also the parameter positions of the
access-descriptor variables of failed side conditions. -/
meta def proveFnWith (f : Name) (pre : Array Nat) :
    MetaM (List Name × Expr × Expr × Array Nat) := do
  let ci ← getConstInfo f
  let lps := ci.levelParams.map mkLevelParam
  forallTelescope ci.type fun xs rty => do
    let α := (← toEStateM rty).appArg!
    let app := mkAppN (mkConst f lps) xs
    let hyps := pre.filterMap fun i => xs[i]?
    let decls := hyps.mapIdx fun j x =>
      (Name.mkSimple s!"hpre{j}", fun (_ : Array Expr) => mkEq
        (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.unclsDescb) x) (mkConst ``Bool.true))
    withLocalDeclsD decls fun hs => do
      needPre.set #[]
      let some body ← withTransparency .all (unfoldDefinition? app)
        | throwError "direct: cannot unfold {f}"
      let pf ← build body α
      let need ← needPre.get
      let idxs := (List.range xs.size).filter fun i => need.contains xs[i]!.fvarId!
      let lbl := fun (st : String) (x : MetaM Expr) =>
        tryCatchRuntimeEx x (fun ex => throwError m!"[{st}] {ex.toMessageData}")
      let pf ← lbl "instantiate" (instantiateMVars pf)
      let ty ← lbl "type" (mkForallFVars (xs ++ hs) (rl α app))
      return (ci.levelParams, ty, ← lbl "abstract" (mkLambdaFVars (xs ++ hs) pf), idxs.toArray)

/-- `proveFnWith`, adding the hypotheses its failed side conditions ask for (at most 3 rounds). -/
meta def proveFn (f : Name) : MetaM (List Name × Expr × Expr) := do
  let mut pre := (← preTable.get).getD f #[]
  for _ in [0:3] do
    buildCache.set {}
    let (lps, ty, pf, need) ← proveFnWith f pre
    let extra := need.filter (!pre.contains ·)
    if extra.isEmpty then
      preTable.modify (·.insert f pre)
      return (lps, ty, pf)
    pre := (pre ++ extra).qsort (· < ·)
  throwError "direct: preconditions for {f} did not settle"

/-- Heartbeat budget (in thousands) per function. -/
meta def fnHeartbeats : Nat := 400000

/-- Length of a failure reason in the report. -/
meta def msgLen : Nat := 600

/-- Prove `RLDirect.f` for each `f`, callee first; print
`name<TAB>ok|fail|kernelfail<TAB>build ms<TAB>kernel ms<TAB>reason`. -/
meta def runDirect (fs : Array Name) (pos0 : Nat := 0) : CommandElabM Unit := do
  let mut proved : Nat := 0; let mut buildMs : Nat := 0; let mut kernelMs : Nat := 0
  let mut failed : Array String := #[]
  for (f, i) in fs.zipIdx do
    if inlineOK.contains f || (← getEnv).contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsGen ++ f) then
      continue
    if f.isAnonymous then
      failed := failed.push s!"{pos0 + i}\tskipped"
      continue
    let monadic ← liftTermElabM do
      let ci ← getConstInfo f
      forallTelescope ci.type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    let t0 ← IO.monoNanosNow
    buildCache.set {}
    let r ← liftTermElabM <|
      (fun x => tryCatchRuntimeEx (Except.ok <$> x) (fun ex => pure (Except.error ex))) <|
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := fnHeartbeats * 1000, initHeartbeats := 0 }) <|
      withCurrHeartbeats (withConfig (fun c => { c with zetaDelta := false }) (proveFn f))
    let t1 ← IO.monoNanosNow
    buildMs := buildMs + (t1 - t0) / 1000000
    match r with
    | .ok (lps, ty, pf) =>
      let nm := `IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsGen ++ f
      let d : TheoremVal := { name := nm, levelParams := lps, type := ty, value := pf }
      let r2 ← observing (liftCoreM (addDecl (.thmDecl d)))
      let t2 ← IO.monoNanosNow
      kernelMs := kernelMs + (t2 - t1) / 1000000
      match r2 with
      | .ok _ => proved := proved + 1
      | .error ex =>
        let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
        failed := failed.push s!"{f}\tkernelfail\t{why}"
    | .error ex =>
      let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
      failed := failed.push s!"{f}\tfail\t{why}"
  if failed.isEmpty then
    logInfo m!"wr_direct: {proved} proved ({buildMs} ms build, {kernelMs} ms kernel)"
  else
    logError m!"wr_direct: {proved} proved, {failed.size} not:\n{"\n".intercalate failed.toList}"

/-- `RLDirect.f` for the functions at the given positions of the call order of `root`. -/
elab "#ug_direct " root:ident " [" idx:num,* "]" : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  runDirect (idx.getElems.filterMap fun i => order[i.getNat]?)

/-- `RLDirect.f` for the positions `a ≤ i < b` of the call order of `root`. -/
elab "#ug_direct_range " root:ident a:num b:num skip:num* : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let sk := skip.map (·.getNat)
  let fs := (order.extract a.getNat b.getNat).zipIdx.map fun (f, i) =>
    if sk.contains (a.getNat + i) then Name.anonymous else f
  runDirect fs a.getNat

/-- `#wr_explain f`: prove `f` and print the side conditions that failed, with their context. -/
elab "#wr_explain " f:ident : command => do
  sideLog.set #[]
  let r ← liftTermElabM <| (fun x => tryCatchRuntimeEx (Except.ok <$> x)
      (fun ex => pure (Except.error ex))) <|
    withConfig (fun c => { c with zetaDelta := false }) (proveFn f.getId)
  let msg := match r with | .ok _ => "built" | .error _ => "error"
  logInfo m!"{msg}; {(← sideLog.get).size} failed side condition(s):\n{Format.joinSep (← sideLog.get).toList (Format.line ++ "----" ++ Format.line)}"

/-- `#ug_direct_check root n`: every monadic function of the call order of `root` has its
`RLDirect` lemma, and there are `n` of them; an error otherwise. -/
elab "#ug_direct_check " root:ident n:num : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let mut count : Nat := 0; let mut missing : Array Name := #[]
  for f in order do
    let monadic ← liftTermElabM do
      forallTelescope (← getConstInfo f).type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    if inlineOK.contains f then continue
    count := count + 1
    unless (← getEnv).contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsGen ++ f) do
      missing := missing.push f
  unless missing.isEmpty do
    throwError "wr_direct_check: {missing.size} without a lemma: {missing.toList.take 10}"
  unless count == n.getNat do
    throwError "wr_direct_check: {count} monadic functions, expected {n.getNat}"
  logInfo m!"wr_direct_check: all {count} monadic functions of {root.getId} proved"

end IsaWitness.Std.MemModel.Bridge.WalkDisj.UnclsDirect

