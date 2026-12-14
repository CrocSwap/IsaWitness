module
public import IsaWitness.Forms.Kit.CallArgs.Heads
public import IsaWitness.Forms.Kit.Raises.Rules
public meta import Lean

/-!
# `ca_walk`: the call-argument walk (cycle-design S3 V2, per-form `callArgs_ok`)

Walks `CA0 p` (`Prog.CallArgs @CensusEncQV2 (fun _ => True) p`) using the same opaque 1-argument
predicate pattern as `vq_walk`. Trivial call arguments (`pac`, `barrier`, `query`, `profile`,
unconditional `exc`, `defect`, `userSys (.hint _)`, `userSys (.dcZva _)`) close automatically;
registered `ca_rule` / `ca_unfold` rows handle kit heads and memory/system calls.
-/

open Lean Meta Elab Tactic Command

namespace IsaWitness.Forms.Kit.CallArgs.Walk
public section

meta initialize caExt :
    SimplePersistentEnvExtension (Name × Option Name) (NameMap (Option Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (h, r) => m.insert h r
    addImportedFn := fun ess =>
        ess.foldl (fun m es => es.foldl (fun m (h, r) => m.insert h r) m) {} }

syntax (name := caRule) "ca_rule " ident ident : command
syntax (name := caUnfold) "ca_unfold " ident : command

meta def addEntry (h : Name) (r : Option Name) (stx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains h do throwErrorAt stx "ca_rule: unknown head {h}"
  if let some l := r then
    unless env.contains l do throwErrorAt stx "ca_rule: unknown lemma {l}"
  if (caExt.getState env).contains h then throwErrorAt stx "ca_rule: {h} registered twice"
  modifyEnv (caExt.addEntry · (h, r))

@[command_elab caRule] meta def elabCaRule : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let l ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  addEntry h (some l) stx
@[command_elab caUnfold] meta def elabCaUnfold : CommandElab := fun stx => do
  let h ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  addEntry h none stx

meta def caName : Name := `IsaWitness.Forms.Kit.CallArgs.Rules.CA
meta def ca0Name : Name := `IsaWitness.Forms.Kit.CallArgs.Rules.CA0
meta def caRawName : Name := `IsaWitness.Std.Prog.CallArgs
meta def progName : Name := `IsaWitness.Std.Prog
meta def formsNs : Name := `IsaWitness.Forms.Impl.Forms

meta def ctorRule (c : Name) : Option Name :=
  match c with
  | `IsaWitness.Std.Prog.done => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_done
  | `IsaWitness.Std.Prog.setRegs => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_setRegs
  | `IsaWitness.Std.Prog.bump => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_bump
  | `IsaWitness.Std.Prog.skip => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_skip
  | `IsaWitness.Std.Prog.peek => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_peek
  | `IsaWitness.Std.Prog.choose => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_choose
  | `IsaWitness.Std.Prog.test => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_test
  | `IsaWitness.Std.Prog.call => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_call
  | `IsaWitness.Std.Prog.raise => some `IsaWitness.Forms.Kit.CallArgs.Rules.ca_raise
  | _ => none

meta def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { synthAssignedInstances := false }

meta def isStop (h : Name) : MetaM Bool := do
  if (ctorRule h).isSome || (caExt.getState (← getEnv)).contains h then return true
  return h == ``ite || h == ``dite || h == ``cond || (← isMatcher h)

meta partial def expose (e : Expr) (fuel : Nat := 200) : MetaM Expr := do
  if fuel = 0 then throwError "ca_walk: exposing the head ran out of fuel{indentExpr e}"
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
  if fuel = 0 then throwError "ca_walk: exposing the case list ran out of fuel{indentExpr e}"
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
  let some h :=
      l'.getAppFn.constName? | throwError "ca_walk: case list has no literal head{indentExpr l'}"
  let laws := match rest with
    | .forallE _ _ (.forallE _ _ (.forallE _ _ _ .instImplicit) .instImplicit) _ => true
    | _ => false
  let lem ← match h with
    | ``List.cons => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesConsLaws else
                       ``IsaWitness.Forms.Kit.Raises.Rules.casesCons)
    | ``List.nil => pure (if laws then ``IsaWitness.Forms.Kit.Raises.Rules.casesNilLaws else
                      ``IsaWitness.Forms.Kit.Raises.Rules.casesNil)
    | _ => throwError "ca_walk: case list head {h} is not a list literal"
  let hc' := mkAppN hc.getAppFn (args.set! 3 l')
  let g ← g.replaceTargetDefEq (.forallE cn cty (.forallE hn hc' rest hbi) bi)
  return some (← g.apply (← mkConstWithFreshMVarLevels lem) { synthAssignedInstances := false })

meta def uncondCQ : Array Name := #[
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_bte,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_svc,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_brk,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_spAlign,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_undef,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_checkSvc,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_pac,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_barrier,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_barrierExt,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_defect,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_dcZva,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_brbeBranch,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_speBranch,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_speOnIsb
]

meta def guardedCQ : Array Name := #[
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_gcsPush,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_gcsPop,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_haltInstruction,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_failDsbTransaction,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_speSetDataVA,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_speSampleExt,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_load64B,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_store64B,
  ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_store64BRet
]

/-- Decomposes conjunctions and existentials in `h : ty` to prove `target`. -/
meta partial def findInGuard (h ty target : Expr) (fuel : Nat := 12) : MetaM (Option Expr) := do
  if fuel = 0 then return none
  if ← isDefEq ty target then return some h
  let tyW ← whnfR ty
  if tyW.isAppOfArity ``And 2 then
    let p := tyW.appFn!.appArg!
    let q := tyW.appArg!
    if let some prf ← findInGuard (mkApp3 (mkConst ``And.right) p q h) q target (fuel - 1) then
      return some prf
    return ← findInGuard (mkApp3 (mkConst ``And.left) p q h) p target (fuel - 1)
  if tyW.isAppOfArity ``Exists 2 then
    -- `∃ s' : State, s'.regs = r ∧ c s' = true`
    let α := tyW.appFn!.appArg!
    let pred := tyW.appArg!
    if let .lam n _ body _ := pred then
      let res? ← withLocalDeclD n α fun fvar => do
        let bty := body.instantiate1 fvar
        let btyW ← whnfR bty
        if btyW.isAppOfArity ``And 2 then
          let eqTy ← Core.betaReduce btyW.appFn!.appArg!
          let cTy ← Core.betaReduce btyW.appArg!
          if eqTy.isAppOfArity ``Eq 3 then
            let lhs := eqTy.appFn!.appArg!
            let rhs := eqTy.appArg!
            if lhs.isProj || lhs.isAppOf `IsaWitness.Std.State.regs then
              -- Rewrite `s'.regs` to `r` in `cTy` via `Eq.ndrec` if `cTy` becomes defEq to `target`
              let predF := mkLambda `x .default (← inferType lhs)
                (cTy.replace fun e => if e == lhs then some (.bvar 0) else none)
              let target' := predF.beta #[rhs]
              let bodyPrf? ← withLocalDeclD `hp bty fun hp => do
                let eqP := mkApp3 (mkConst ``And.left) eqTy cTy hp
                let cP := mkApp3 (mkConst ``And.right) eqTy cTy hp
                let recPrf ← mkEqNDRec predF cP eqP
                let some inner ← findInGuard recPrf target' target (fuel - 1) | return none
                return some (← mkLambdaFVars #[fvar, hp] inner)
              if let some bodyPrf := bodyPrf? then
                return some (← mkAppM ``Exists.elim #[h, bodyPrf])
        return none
      if res?.isSome then return res?
  -- Check if `ty` is `(a && b) = true`
  if tyW.isAppOfArity ``Eq 3 && tyW.appArg!.isConstOf ``Bool.true then
    let lhs ← whnfR tyW.appFn!.appArg!
    if lhs.isAppOfArity ``and 2 then
      let a := lhs.appFn!.appArg!
      let b := lhs.appArg!
      let hAnd ← mkAppM ``Bool.and_eq_true #[a, b]
      let hPair ← mkAppM ``Iff.mp #[hAnd, h]
      let pTy ← mkEq a (mkConst ``Bool.true)
      let qTy ← mkEq b (mkConst ``Bool.true)
      let hL := mkApp3 (mkConst ``And.left) pTy qTy hPair
      if let some prf ← findInGuard hL pTy target (fuel - 1) then
        return some prf
      return ← findInGuard (mkApp3 (mkConst ``And.right) pTy qTy hPair) qTy target (fuel - 1)
  return none

/-- Closes a boolean guard goal `g` by searching the local context's `G s.regs` hypotheses. -/
meta def closeGuard (g : MVarId) : MetaM Bool := g.withContext do
  let target ← whnfR (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some prf ← observing? (do
        let some p ← findInGuard (mkFVar d.fvarId) d.type target | throwError ""
        return p) then
      g.assign prf
      return true
  return false

/-- Closes a `CensusEncQV2 s c` side goal for unconditional or guarded calls. -/
meta partial def closeCallArg (g : MVarId) (t : Expr) : TacticM Unit := g.withContext do
  let args := t.getAppArgs
  let c ← whnfD args.back!.headBeta
  let t' := mkAppN t.getAppFn (args.pop.push c)
  let g ← g.replaceTargetDefEq t'
  for l in uncondCQ do
    if let some [] ← observing? (withTransparency .reducible (applyConst g l)) then return
  if let some [gh1, gh2] ← observing? (withTransparency .reducible
      (applyConst g ``IsaWitness.Forms.Kit.CallArgs.Rules.cq_hint_ne)) then
    if let some [] ← observing? (do
        let r1 ← evalTacticAt (← `(tactic| intro hc; cases hc)) gh1
        let r2 ← evalTacticAt (← `(tactic| intro hc; cases hc)) gh2
        unless r1.isEmpty && r2.isEmpty do throwError ""
        return ([] : List MVarId)) then return
  for l in guardedCQ do
    if let some [gh] ← observing? (withTransparency .reducible (applyConst g l)) then
      if ← closeGuard gh then return
      -- Try `Or.inl` / `Or.inr` if `gh` is a disjunction (e.g. `store64BRet`)
      let ght ← whnfR (← gh.getType)
      if ght.isAppOfArity ``Or 2 then
        if let some [gl] ← observing? (applyConst gh ``Or.inl) then
          if ← closeGuard gl then return
        if let some [gr] ← observing? (applyConst gh ``Or.inr) then
          if ← closeGuard gr then return
  if c.getAppFn.constName? == some ``ite || c.getAppFn.constName? == some ``dite ||
      c.getAppFn.constName? == some ``cond then
    if let some gs ← splitTarget? g then
      for g' in gs do
        closeCallArg g' (← whnfR (← g'.getType))
      return
  throwError "ca_walk: unhandled CensusEncQV2 side goal{indentExpr t'}"

meta def sizeLemmas : Array Name := #[
  `IsaWitness.Forms.Kit.CallArgs.Mem.bytesOK_1,
  `IsaWitness.Forms.Kit.CallArgs.Mem.bytesOK_2,
  `IsaWitness.Forms.Kit.CallArgs.Mem.bytesOK_4,
  `IsaWitness.Forms.Kit.CallArgs.Mem.bytesOK_8,
  `IsaWitness.Forms.Kit.CallArgs.Mem.bytesOK_16,
  `IsaWitness.Forms.Kit.CallArgs.Mem.pairBytesOK_8,
  `IsaWitness.Forms.Kit.CallArgs.Mem.pairBytesOK_16,
  `IsaWitness.Forms.Kit.CallArgs.Mem.intBytesOK_1,
  `IsaWitness.Forms.Kit.CallArgs.Mem.intBytesOK_2,
  `IsaWitness.Forms.Kit.CallArgs.Mem.intBytesOK_4,
  `IsaWitness.Forms.Kit.CallArgs.Mem.intBytesOK_8,
  `IsaWitness.Forms.Kit.CallArgs.Mem.intBytesOK_16,
  `IsaWitness.Forms.Kit.CallArgs.Mem.atomicBitsOK_8,
  `IsaWitness.Forms.Kit.CallArgs.Mem.atomicBitsOK_16,
  `IsaWitness.Forms.Kit.CallArgs.Mem.atomicBitsOK_32,
  `IsaWitness.Forms.Kit.CallArgs.Mem.atomicBitsOK_64,
  `IsaWitness.Forms.Kit.CallArgs.Mem.atomicBitsOK_128,
  `IsaWitness.Forms.Kit.CallArgs.Mem.elsz32_ok,
  `IsaWitness.Forms.Kit.CallArgs.Mem.elsz64_ok
]

/-- Recursively unfolds the first `ite`/`dite`/`cond`/`match` hidden inside a numeric size expr. -/
meta partial def exposeSizeIte (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel = 0 then return e
  let e' ← whnfCore e
  if e'.getAppFn.constName? == some ``ite || e'.getAppFn.constName? == some ``dite ||
     e'.getAppFn.constName? == some ``cond then
    return e'
  if let some h := e'.getAppFn.constName? then
    if h == `IsaWitness.Forms.Impl.LdstKit.dbytes ||
       h == `IsaWitness.Forms.Impl.LdstKit.pbytes ||
       h == `IsaWitness.Forms.Impl.LdstKit.pbytes2 ||
       h == `IsaWitness.Forms.Impl.LdstKit.ExclPair.dbytes ||
       h == `IsaWitness.Forms.Impl.LdstKit.ExclPairLoad.dbytes ||
       h == `IsaWitness.Forms.Impl.LdstKit.OrderedWB.dbytes ||
       h == ``Nat.cast || h == ``HMul.hMul then
      let args := e'.getAppArgs
      let mut changed := false
      let mut newArgs := args
      for i in [:args.size] do
        let a := args[i]!
        if (← inferType a).isConstOf ``Nat then
          let a' ← exposeSizeIte a (fuel - 1)
          if a' != a then
            newArgs := newArgs.set! i a'
            changed := true
      if changed then return mkAppN e'.getAppFn newArgs
      return e'
  match ← withTransparency .default (unfoldDefinition? e') with
  | some u => exposeSizeIte u (fuel - 1)
  | none => return e'

/-- Closes `BytesOK`, `PairBytesOK`, `Int` size disjunctions, and atomic bit-width existentials
by unfolding `ite`/`dite`/`cond` branches and matching concrete `rfl` lemmas. -/
meta partial def closeSizeGoal (g : MVarId) (fuel : Nat := 12) : TacticM Bool := g.withContext do
  if fuel = 0 then return false
  for l in sizeLemmas do
    if let some [] ← observing? (applyConst g l) then return true
  if let some gs ← observing? (do
      let some gs ← splitTarget? g | throwError ""
      return gs) then
    for g' in gs do
      unless ← closeSizeGoal g' (fuel - 1) do return false
    return true
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.BytesOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.PairBytesOK then
    let n' ← exposeSizeIte t.appArg!
    if n' != t.appArg! then
      let g' ← g.replaceTargetDefEq (mkApp t.appFn! n')
      return ← closeSizeGoal g' (fuel - 1)
  if t.isAppOfArity ``Or 2 then
    let lhs := t.appFn!.appArg!
    if lhs.isAppOfArity ``Eq 3 then
      let sz := lhs.appFn!.appArg!
      let sz' ← exposeSizeIte sz
      if sz' != sz then
        let t' := t.replace fun e => if e == sz then some sz' else none
        let g' ← g.replaceTargetDefEq t'
        return ← closeSizeGoal g' (fuel - 1)
  if t.isAppOfArity ``Exists 2 then
    -- `∃ n, k = 8 * n ∧ BytesOK n`
    let pred := t.appArg!
    if let .lam _ _ body _ := pred then
      if body.isAppOfArity ``And 2 then
        let eqTy := body.appFn!.appArg!
        if eqTy.isAppOfArity ``Eq 3 then
          let k := eqTy.appFn!.appArg!
          let k' ← exposeSizeIte k
          if k' != k then
            let t' := t.replace fun e => if e == k then some k' else none
            let g' ← g.replaceTargetDefEq t'
            return ← closeSizeGoal g' (fuel - 1)
  return false

meta def step (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOf `IsaWitness.Std.Cycle.Proof.CensusEncQV2 then
    closeCallArg g t
    return []
  if t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.ReadAccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.WriteAccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.ReadPAccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.WritePAccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.AtomicAccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.AccOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.AccGPROK then
    if ← closeGuard g then return []
    if let some [] ← observing? (evalTacticAt (← `(tactic| contradiction)) g) then return []
    throwError "ca_walk: could not close AccOK side goal{indentExpr t}"
  if t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.BytesOK ||
     t.isAppOf `IsaWitness.Forms.Kit.CallArgs.Mem.PairBytesOK then
    if ← closeSizeGoal g then return []
    throwError "ca_walk: could not close BytesOK side goal{indentExpr t}"
  if t.isAppOfArity ``Or 2 || t.isAppOfArity ``Exists 2 then
    if ← closeSizeGoal g then return []
  if (← isClass? t).isSome then
    if let some inst ← synthInstance? t then
      g.assign inst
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
      throwError "ca_walk: equation is not rfl{indentExpr t}"
    g.assign (← mkEqRefl t.appArg!)
    return []
  if t.isAppOf caRawName then
    return ← applyConst g ``IsaWitness.Forms.Kit.CallArgs.Rules.of_ca
  if t.isAppOf ca0Name then
    return ← applyConst g ``IsaWitness.Forms.Kit.CallArgs.Rules.ca0_of_ca
  unless t.isAppOf caName do
    throwError "ca_walk: no rule for the goal{indentExpr t}"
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
      if let some gs ← observing? (do
          let [g0] ← applyConst g ``IsaWitness.Forms.Kit.CallArgs.Rules.ca_of_ca0
            | throwError ""
          g0.apply (mkFVar d.fvarId)) then
        if gs.isEmpty then return []
    throwError "ca_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "ca_walk: program head is not a constant{indentExpr p}"
  if let some r := ctorRule h then
    if h == `IsaWitness.Std.Prog.test then
      let tr := ``IsaWitness.Forms.Kit.CallArgs.Rules.ca_test_regs
      if let some gs ← observing? (applyConst g tr) then
        return gs
    if h == `IsaWitness.Std.Prog.call then
      for mr in #[
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_memRead_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_memReadP_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_memWrite_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_memWriteP_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_memAtomic_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_setExclusive_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_exclusivePass_G,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_alignAbort_read,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_alignAbort_write,
        `IsaWitness.Forms.Kit.CallArgs.Mem.ca_pacAuth_read] do
        if let some gs ← observing? (applyConst g mr) then return gs
    return ← applyConst g r
  match (caExt.getState (← getEnv)).find? h with
  | some (some l) =>
    if let some gs ← observing? (applyConst g l) then return gs
    let [g0] ← applyConst g ``IsaWitness.Forms.Kit.CallArgs.Rules.ca_of_ca0
      | throwError "ca_walk: ca_of_ca0 failed"
    return ← applyConst g0 l
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition? p)
      | throwError "ca_walk: cannot unfold {h}"
    return [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))]
  | none =>
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      let some gs ← splitTarget? g | throwError "ca_walk: split failed at {h}"
      return gs
    throwError "ca_walk: no ca_rule/ca_unfold row for head {h}{indentExpr p}"

meta partial def walk (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← step g do walk g'

elab "ca_walk" : tactic => do
  for g in ← getUnsolvedGoals do walk g
  setGoals []

end
end IsaWitness.Forms.Kit.CallArgs.Walk
