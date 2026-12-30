/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRulesS
public import IsaWitness.Std.MemModel.Bridge.DCone.D024
public meta import Lean
public section
/-!
# EL0-start generator (D2703)

A fork of the Covered generator (`Covered/Gen.lean`) for `ZLog` (`EL0/Pred.lean`): from
`PSTATE.EL = 0`, no valued NV2 write, and a normal return keeps `EL = 0`. Differences:
* register writes are proved by `z_writeReg` with the side condition that the write keeps `EL = 0`;
* `readReg PSTATE >>= k` puts `w.EL = 0` in context (`z_readPSTATE_bind`, lifted `…E`);
* `ite` puts its condition in context (`z_ite`, `z_iteE`), and a branch whose context is
  contradictory (an EL0-only guard) is closed by `z_false`;
* the access-descriptor machinery checks `zOk` (not NV2) instead of `okDescb`;
* `tryCatch` has no rule (it is composed at the cycle level).
Every term is checked by the kernel (`addDecl`); a failure fails the module.
-/
open Lean Meta Elab Command

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

theorem origPost_true {α : Type} (p : ArmFull.SailM α) : OrigPost p (fun _ => True) :=
  fun _ _ _ _ _ _ _ => trivial

theorem origPost_ite_same {α : Type} {c : Prop} [Decidable c] {t e : ArmFull.SailM α} {Q : α → Prop}
    (ht : OrigPost t Q) (he : OrigPost e Q) :
    OrigPost (if c then t else e) Q := by
  split
  · exact ht
  · exact he

theorem origPost_ite {α : Type} {c : Prop} [Decidable c] {t e : ArmFull.SailM α} {Qt Qe : α → Prop}
    (ht : OrigPost t Qt) (he : OrigPost e Qe) :
    OrigPost (if c then t else e) (fun a => (c → Qt a) ∧ (¬ c → Qe a)) := by
  intro s m u hu a t' h
  split at h
  · exact ⟨fun _ => ht s m u hu a t' h, fun hnc => absurd ‹c› hnc⟩
  · exact ⟨fun hc => absurd hc ‹¬ c›, fun _ => he s m u hu a t' h⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct

meta def RL : Name := ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigS

/-- State predicates of the modes. -/
meta def eE : Expr := mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OEL0S
meta def eT : Expr := mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OTT
meta def eF : Expr := mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OFF

/-- The current mode `(A, B)`: the goal is `ZP A B`. -/
meta initialize modeRef : IO.Ref (Expr × Expr) ← IO.mkRef (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OEL0S, mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OEL0S)

meta def getMode : MetaM (Expr × Expr) := modeRef.get

/-- Prove a callee's lemma in a mode on demand (set by `runDirect`). -/
meta initialize ensureRef : IO.Ref (Name → (Expr × Expr) → MetaM Bool) ←
  IO.mkRef (fun _ _ => pure false)

/-- Lemmas already tried on demand. -/
meta initialize triedRef : IO.Ref (Std.HashSet Name) ← IO.mkRef {}

meta def withMode {γ : Type} (m : Expr × Expr) (x : MetaM γ) : MetaM γ := do
  let old ← modeRef.get
  modeRef.set m
  try x finally modeRef.set old

/-- Lemma-name prefix of a mode. -/
meta def modePfx (m : Expr × Expr) : Name :=
  if m.1 == eE && m.2 == eE then `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen
  else if m.1 == eE && m.2 == eT then `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX
  else if m.1 == eT && m.2 == eT then `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenU
  else `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenN

/-- `Imp A B` for the mode predicates, decided syntactically. -/
meta def impB (a b : Expr) : Bool := a == b || b == eT || a == eF

/-- A proof of `Imp a b`. -/
meta def impPf (a b : Expr) : MetaM Expr := do
  if a == b then return mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.oimp_refl) a
  if a == eE && b == eT then return mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.oel0S_imp_tt
  if a == eF then return mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.oimp_F) b
  if a == eE && b.isConstOf ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OEL0 then
    return mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.oel0S_imp_oel0
  throwError "direct: no Imp {a} {b}"

/-- The modes, in the order callee lemmas are looked up for the goal mode `m`. -/
meta def modesFor (m : Expr × Expr) : List (Expr × Expr) :=
  let canon := [(eE, eE), (eT, eT), (eT, eF), (eE, eT)]
  canon.filter (· == m) ++ canon.filter fun (a, b) => (a, b) != m && impB m.1 a && impB b m.2

meta def leafLemmas : List (Name × Name) :=
  [(``EStateM.throw, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_throw),
   (``Sail.ConcurrencyInterfaceV1.PreSail.readReg, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_readReg),
   (``Sail.ConcurrencyInterfaceV1.PreSail.writeReg,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_writeReg_ows),
   (``Sail.ConcurrencyInterfaceV1.PreSail.occLabel, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_occ),
   (``Sail.ConcurrencyInterfaceV1.PreSail.chooseAt,
     ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_chooseAt),
   (``Sail.ConcurrencyInterfaceV1.PreSail.choose, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_choose),
   (``Sail.ConcurrencyInterfaceV1.PreSail.logEvent, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_log),
      (``dite, ``IsaWitness.Std.MemModel.Bridge.EL0.diteG),
   (``Functor.map, ``IsaWitness.Std.MemModel.Bridge.EL0.mapG),
   (``EStateM.map, ``IsaWitness.Std.MemModel.Bridge.EL0.mapG),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.forInIntG),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.forInListG),
   (``List.forM, ``IsaWitness.Std.MemModel.Bridge.EL0.forMG),
   (``IntRange.forIn'.loop, ``IsaWitness.Std.MemModel.Bridge.EL0.intLoopG),
   (``WellFounded.Nat.fix, ``IsaWitness.Std.MemModel.Bridge.EL0.natFixG),
   (``ArmFull.sailUntilFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.untilG),
   (``ArmFull.sailWhileFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.whileG),
   (``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run, ``IsaWitness.Std.MemModel.Bridge.EL0.runME),
   (``ArmFull.SailME.run, ``IsaWitness.Std.MemModel.Bridge.EL0.runSME),
   (``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_runME_ni),
   (``ArmFull.SailME.run, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_runSME_ni),
   (``Eq.ndrec_symm, ``IsaWitness.Std.MemModel.Bridge.EL0.ndrecG)]

/-- Where callee lemmas are looked up. -/
meta def calleePfx : List Name := [`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen]

/-- `t` unfolded step by step to `EStateM ε σ α`. -/
meta partial def toEStateM (t : Expr) : MetaM Expr := do
  let t ← whnfCore t
  if t.isAppOfArity ``EStateM 3 then return t
  match ← unfoldDefinition? t with
  | some t' => toEStateM t'
  | none => throwError "direct: not an EStateM computation: {t}"

meta def rlWith (m : Expr × Expr) (α e : Expr) : Expr := mkAppN (mkConst RL) #[eE, m.1, m.2, α, e]
/-- The goal-kind marker of the no-inl pass (`EL0.NI`): the mode `(eNI, eNI)`. -/
meta def eNI : Expr := mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.NI

/-- `NI e` for `e : M (Except (Sail.Error _ ⊕ β) γ)`, `α = Except (Sail.Error _ ⊕ β) γ`. -/
meta def niGoal (α e : Expr) : MetaM Expr := do
  let α' ← whnfR α
  unless α'.isAppOfArity ``Except 2 do throwError "direct: NI at a non-Except type {α}"
  let ε ← whnfR (α'.getArg! 0)
  unless ε.isAppOfArity ``Sum 2 do throwError "direct: NI at error type {ε}"
  return mkApp3 (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.NI) (ε.getArg! 1) (α'.getArg! 1) e

meta def rl (α e : Expr) : MetaM Expr := do
  let m ← getMode
  if m.1 == eNI then niGoal α e else return rlWith m α e

meta def failHead (e : Expr) : MetaM α := do
  let k := match e.getAppFn with
    | .const n _ => toString n | .fvar _ => "fvar" | .lam .. => "lam" | .letE .. => "let"
    | .mdata .. => "mdata" | .proj .. => "proj" | .mvar .. => "mvar" | _ => "other"
  throwError "direct: no rule for head {k}"

/-- The closure argument of a generic lemma, assigned before unification. -/
meta def closedArg (mv : Expr) : MetaM Bool := do
  let t ← instantiateMVars (← inferType mv)
  if t.isAppOf ``IsaWitness.Std.MemModel.Bridge.EL0.ClosedCore then
    let (a, b) ← getMode
    if a == eE && b == eE then isDefEq mv (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origSClosedES)
    else if a == eT && b == eT then isDefEq mv (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origSClosedTS)
    else pure false
  else pure true

/-- `P`, `allowed` and the closure proof, as arguments of a generic lemma. -/
meta def closArgs : MetaM (Array Expr) := do
  let (a, b) ← getMode
  let C ← if a == eE && b == eE then pure (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origSClosedES)
    else if a == eT && b == eT then pure (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origSClosedTS)
    else throwError "direct: mixed mode at a generic rule"
  let t ← inferType C
  return #[t.appArg!, C]

/-- Probe: cone functions that are inlined at their call sites (sizes become concrete there). -/
meta def inlineOK : List Name := []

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
  [(``MonadExcept.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.throwE),
   (``MonadExceptOf.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.throwE),
   (``ArmFull.SailME.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.throwSME),
   (``ExceptT.lift, ``IsaWitness.Std.MemModel.Bridge.EL0.liftE),
   (``MonadLiftT.monadLift, ``IsaWitness.Std.MemModel.Bridge.EL0.monadLiftE),
   (``MonadLift.monadLift, ``IsaWitness.Std.MemModel.Bridge.EL0.monadLiftE),
   (``liftM, ``IsaWitness.Std.MemModel.Bridge.EL0.monadLiftE),
   (``Functor.map, ``IsaWitness.Std.MemModel.Bridge.EL0.mapE),
   (``dite, ``IsaWitness.Std.MemModel.Bridge.EL0.diteE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.forInIntE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.forInListE),
   (``IntRange.forIn'.loop, ``IsaWitness.Std.MemModel.Bridge.EL0.intLoopE),
   (``ArmFull.sailUntilFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.untilE),
   (``ArmFull.sailWhileFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.whileE)]

/-- Access-descriptor variables of the side conditions that failed in the current function. -/
meta initialize needPre : IO.Ref (Array (FVarId × Name)) ← IO.mkRef #[]

/-- Failed side conditions with their context (for `#z_explain`). -/
meta initialize sideLog : IO.Ref (Array Format) ← IO.mkRef #[]

/-- Per function: the parameter positions that carry an `okDescb _ = true` hypothesis. -/
meta initialize preTable : IO.Ref (Std.HashMap Name (Array (Nat × Name))) ← IO.mkRef {}

/-- The `Post` lemma of a builder application `p`, if `p`'s head is a `CreateAccDesc*`. -/
meta partial def builderPost? (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  if p.isAppOfArity ``ite 5 then
    let c := p.getArg! 1; let inst := p.getArg! 2; let t := p.getArg! 3; let e := p.getArg! 4
    let pt? ← builderPost? t
    let pe? ← builderPost? e
    match pt?, pe? with
    | some pt, some pe =>
      let tyt ← whnfR (← inferType pt)
      let tye ← whnfR (← inferType pe)
      let α := tyt.getArg! 0
      let qt := tyt.getArg! 2
      let qe := tye.getArg! 2
      if ← isDefEq qt qe then
        return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origPost_ite_same)
          #[α, c, inst, t, e, qt, pt, pe])
      else
        return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origPost_ite)
          #[α, c, inst, t, e, qt, qe, pt, pe])
    | some pt, none =>
      if e.consumeMData.isAppOfArity ``Pure.pure 4 then
        let tyt ← whnfR (← inferType pt)
        let α := tyt.getArg! 0
        let qt := tyt.getArg! 2
        let pe := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origPost_true) #[α, e]
        let qe := mkLambda `a .default α (mkConst ``True)
        return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origPost_ite)
          #[α, c, inst, t, e, qt, qe, pt, pe])
      return none
    | _, _ => return none
  let some n := p.getAppFn.constName? | return none
  let lem := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders ++ Name.mkSimple n.getString!
  unless n.getPrefix == `ArmFull.Functions && (← getEnv).contains lem do return none
  return some (mkAppN (mkConst lem) p.getAppArgs)

/-- A proof of `okDescb d = true` from the local context: a hypothesis `okDescb d' = true` or
`d'.acctype = t` (a builder post) with `d'` equal to `d` up to let-bound variables, or `d`'s
own access type when it reduces to a constant. -/
meta partial def checkDescHyp (predName : Name) (d goal e ty : Expr) : MetaM (Option Expr) := do
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0; let b := ty.getArg! 1
    if let some pf ← checkDescHyp predName d goal (mkAppN (mkConst ``And.left) #[a, b, e]) a then
      return some pf
    return ← checkDescHyp predName d goal (mkAppN (mkConst ``And.right) #[a, b, e]) b
  if let some (_, l, r) := ty.eq? then
    if r.isConstOf ``Bool.true then
      if l.isAppOfArity predName 1 then
        if ← isDefEq l.appArg! d then
          return some (← mkExpectedTypeHint e goal)
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB_of_writeB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB_of_readB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB_of_writeB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB' &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB'_of_inScopeB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB' &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB'_of_readOrFetch) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB_of_dataReadB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB_of_dataWriteB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB_of_dataReadB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB_of_dataWriteB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB' &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB'_of_dataReadNFB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB) d) (mkConst ``Bool.true))])
      if predName == ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB &&
          l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB 1 then
        if ← isDefEq l.appArg! d then
          return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB_of_dataReadNFB) #[d, ← mkExpectedTypeHint e (← mkEq (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB) d) (mkConst ``Bool.true))])
  return none

/-- `s`, if `d` is `{ s with noret := b }` up to let-bound variables. -/
meta def noretBase? (d : Expr) : MetaM (Option Expr) := do
  let v ← withConfig (fun c => { c with zetaDelta := true }) (whnfR d)
  unless v.isAppOf ``ArmFull.AccessDescriptor.mk do return none
  let fields := getStructureFields (← getEnv) ``ArmFull.AccessDescriptor
  let as := v.getAppArgs
  unless as.size == fields.size && fields.back? == some `noret do return none
  let mut base : Option Expr := none
  for i in [0:as.size - 1] do
    let a := as[i]!.consumeMData
    unless a.isAppOfArity (``ArmFull.AccessDescriptor ++ fields[i]!) 1 do return none
    match base with
    | none => base := some a.appArg!
    | some s => unless a.appArg! == s do return none
  return base

meta partial def okDescPf (predName : Name) (d : Expr) : MetaM (Option Expr) := withConfig (fun c => { c with zetaDelta := true }) do
  let goal ← mkEq (mkApp (mkConst predName) d) (mkConst ``Bool.true)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some pf ← checkDescHyp predName d goal decl.toExpr ty then
      return some pf
  -- none of the predicates reads the field `noret`
  if let some s ← noretBase? d then
    if let some pf ← okDescPf predName s then return some (← mkExpectedTypeHint pf goal)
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

/-- An `Eq` side condition: `rfl` when defeq, else a small tactic using the assert
hypotheses in context. -/
meta def sideEq (body : Expr) : MetaM Expr := do
  let lhs := body.appFn!.appArg!; let rhs := body.appArg!
  if ← isDefEq lhs rhs then return ← mkEqRefl lhs
  for pn in [``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB,
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB',
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB,
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB,
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB,
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB,
             ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDcB'] do
    if lhs.isAppOfArity pn 1 && rhs.isConstOf ``Bool.true then
      if let some pf ← okDescPf pn lhs.appArg! then return pf
  let g ← mkFreshExprMVar body
  try
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry do
      Lean.Elab.Tactic.run g.mvarId! <| Lean.Elab.Tactic.withoutRecover do
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          first
          | assumption
          | (intro _ h; exact h)
          | (intro _ _; assumption)
          | (exfalso; simp (config := { zetaDelta := true }) only [beq_iff_eq, bne_iff_ne, ne_eq,
              Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, ArmFull.Functions.EL0, ArmFull.Functions.EL1,
              ArmFull.Functions.EL2, ArmFull.Functions.EL3, beq_self_eq_true] at *; done)
          | (exfalso; simp_all (config := { zetaDelta := true }) [ArmFull.Functions.EL0,
              ArmFull.Functions.EL1, ArmFull.Functions.EL2, ArmFull.Functions.EL3]; done)
          | (intro _ _; simp_all (config := { zetaDelta := true }); done)
          | (simp_all (config := { zetaDelta := true, decide := true }); done)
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
      let pn := if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataWriteB
      else if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadB
      else if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accReadOrFetchNFB
      else if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDataReadNFB
      else if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB' 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeNFB'
      else if lhs.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDcB' 1 then
        ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDcB'
      else ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accInScopeB
      needPre.modify (·.push (fv, pn))
      -- a post hypothesis `fv.acctype = d0.acctype` passes the need on to `d0`
      for h in ← getLCtx do
        if let some (_, l, r) := (← instantiateMVars h.type).eq? then
          if l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 && l.appArg! == .fvar fv &&
              r.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 then
            todo := todo ++ (collectFVars {} r.appArg!).fvarIds.toList
  if (← sideLog.get).size < 20 then
    sideLog.modify (·.push (← Meta.ppGoal g.mvarId!))
  mkEqRefl lhs

/-- `readReg SPESampleInFlight` (either register-read form). -/
meta def isReadIdle (e : Expr) : Bool :=
  let e := e.consumeMData
  ((e.isAppOfArity ``ArmFull.readReg 2 && e.appArg!.isConstOf ``ArmFull.Register.SPESampleInFlight) ||
   (e.isAppOfArity ``Sail.ConcurrencyInterfaceV1.PreSail.readReg 6 &&
     e.appArg!.isConstOf ``ArmFull.Register.SPESampleInFlight))

/-- `StatisticalProfilingEnabled ()`. -/
meta def isSpeEnabled (e : Expr) : Bool :=
  e.consumeMData.isAppOf ``ArmFull.Functions.StatisticalProfilingEnabled

/-- `readReg PSTATE` (either register-read form). -/
meta def isReadPSTATE (e : Expr) : Bool :=
  let e := e.consumeMData
  ((e.isAppOfArity ``ArmFull.readReg 2 && e.appArg!.isConstOf ``ArmFull.Register.PSTATE) ||
   (e.isAppOfArity ``Sail.ConcurrencyInterfaceV1.PreSail.readReg 6 &&
     e.appArg!.isConstOf ``ArmFull.Register.PSTATE))

/-- The local variables the leaf proofs built so far use (contradictions, side conditions): a
cached proof is reused only where they are in scope, which its key does not show. -/
meta initialize usedRef : IO.Ref (Array FVarId) ← IO.mkRef #[]

/-- Track hypothesis use in the cache (the retry of a function whose proof leaked one). -/
meta initialize preciseRef : IO.Ref Bool ← IO.mkRef false
meta initialize depsCache : IO.Ref (Std.HashMap (Expr × Expr) (Array FVarId)) ← IO.mkRef {}

/-- Record the local variables of a leaf proof. -/
meta def noteUsed (pf : Expr) : MetaM Unit := do
  unless ← preciseRef.get do return
  let pf ← instantiateMVars pf
  let st := Lean.collectFVars {} pf
  -- only hypotheses: a proof's other variables are in its key
  let hyps ← st.fvarIds.filterM fun f => do
    let some d := (← getLCtx).find? f | return false
    isProp d.type
  unless hyps.isEmpty do
    usedRef.modify fun u => hyps.foldl (fun u f => if u.contains f then u else u.push f) u

/-- A proof of `False` from the local context (an unreachable branch), if a short search finds one. -/
meta def falsePfCore : MetaM (Option Expr) := do
  let g ← mkFreshExprMVar (mkConst ``False)
  try
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry do
      Lean.Elab.Tactic.run g.mvarId! <| Lean.Elab.Tactic.withoutRecover do
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          first
          | contradiction
          | (simp (config := { zetaDelta := true }) only [beq_iff_eq, bne_iff_ne, ne_eq,
              Bool.not_eq_true, Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_true_eq] at *; done)
          | (simp_all (config := { zetaDelta := true }); done)
          | (simp_all (config := { zetaDelta := true }) [ArmFull.Functions.EL0,
              ArmFull.Functions.EL1, ArmFull.Functions.EL2, ArmFull.Functions.EL3]; done)))
    if gs.isEmpty then
      let pf ← instantiateMVars g
      unless pf.hasSorry do return some pf
  catch _ => pure ()
  return none

/-- `falsePfCore`, keeping the messages its failed attempts log out of the report. -/
meta def falsePf : MetaM (Option Expr) := do
  let msgs := (← getThe Core.State).messages
  let r ← falsePfCore
  modifyThe Core.State fun st => { st with messages := msgs }
  if let some pf := r then noteUsed pf
  return r

/-- Probe: `ArmFull.assert c msg` (or its `PreSail` form) at the head of `e`, possibly lifted. -/
meta def hasAssert (e : Expr) : Bool :=
  (e.find? fun x => x.isAppOf ``ArmFull.assert || x.isAppOf ``Sail.ConcurrencyInterfaceV1.PreSail.assert).isSome

/-- The proofs built for the current function. -/
meta initialize buildCache : IO.Ref (Std.HashMap (Expr × Expr) Expr) ← IO.mkRef {}

/-- Run `x`, dropping the proofs it caches. -/
meta def scopedCache {γ : Type} (x : MetaM γ) : MetaM γ := do
  let saved ← buildCache.get
  try x finally buildCache.set saved

/-- Scope the cache to each branch of an `if` (`#z` retry for a cache leak across branches). -/
meta initialize branchScopeRef : IO.Ref Bool ← IO.mkRef false

/-- The branch hypotheses (`if`/`dite` conditions) introduced so far: a proof that uses one is
not cached, since the other branch would reuse it out of scope. -/
meta initialize branchHyps : IO.Ref (Std.HashSet FVarId) ← IO.mkRef {}

/-- Keep proofs that use a branch hypothesis out of the cache (the retry for a leak). -/
meta initialize hypNoCacheRef : IO.Ref Bool ← IO.mkRef false

/-- Run `x` with a branch-scoped cache when `branchScopeRef` is set. -/
meta def bScope {γ : Type} (x : MetaM γ) : MetaM γ := do
  if ← branchScopeRef.get then scopedCache x else x

/-- Build a proof of `MemReify t` via `Bridge.Direct.build` (`ReadLogged.1`). -/
meta def buildMR (t α : Expr) : MetaM Expr := do
  let t' ← Lean.Meta.zetaReduce t
  let pf ← IsaWitness.Std.MemModel.Bridge.Direct.build t' α
  mkAppM ``And.left #[pf]

/-- Rules of the no-inl pass inside `ExceptT.run`, by head (`EL0/Pred.lean`). -/
meta def niRunLemmas : List (Name × Name) :=
  [(``Bind.bind, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_bindE),
   (``Pure.pure, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_pureE),
   (``ite, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_iteE),
   (``dite, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_diteE),
   (``MonadExcept.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throw),
   (``MonadExceptOf.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throw),
   (``throwThe, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throw),
   (``ArmFull.SailME.throw, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throwSME),
   (``ExceptT.lift, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_liftE),
   (``MonadLiftT.monadLift, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_monadLiftE),
   (``MonadLift.monadLift, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_monadLiftE),
   (``liftM, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_monadLiftE),
   (``Functor.map, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_mapE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_forInIntE),
   (``ForIn.forIn, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_forInListE),
   (``IntRange.forIn'.loop, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_intLoopE),
   (``ArmFull.sailUntilFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_untilE),
   (``ArmFull.sailWhileFuelM, ``IsaWitness.Std.MemModel.Bridge.EL0.ni_whileE)]

/-- `e` without its head lets and beta-redexes. -/
meta partial def zetaHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => zetaHead (b.instantiate1 v)
  | .app (.lam _ _ b _) v => zetaHead (b.instantiate1 v)
  | e => e

/-- `HDE F = HDE w` (`EdscrRMW.lean`) for `F` built from `w` by `updateSubrange`s away from bit 14,
through the `_update_EDSCR_Type_*` field updaters (unfolded); `none` otherwise (an `HDE` write). -/
meta partial def hdeChain (w F : Expr) : MetaM (Option Expr) := do
  let F := zetaHead F
  if F == w then
    return some (← mkEqRefl (mkApp (mkConst ``ArmFull.Functions._get_EDSCR_Type_HDE) w))
  if F.isAppOfArity ``Sail.BitVec.updateSubrange 5 then
    let G := F.getArg! 1; let hi := F.getArg! 2; let lo := F.getArg! 3; let y := F.getArg! 4
    let some hin ← evalNat hi | return none
    let some lon ← evalNat lo | return none
    unless (hin < 14 || 15 ≤ lon) && lon ≤ hin do return none
    let some hG ← hdeChain w G | return none
    let c := mkAppN (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `hde_updateSubrange)) #[G, hi, lo, y]
    let d1 := (← whnfD (← inferType c)).bindingDomain!
    let c := mkApp c (← mkDecideProof d1)
    let d2 := (← whnfD (← inferType c)).bindingDomain!
    let c := mkApp c (← mkDecideProof d2)
    return some (← mkEqTrans c hG)
  if let some n := F.getAppFn.constName? then
    if n.components.getLast!.toString.startsWith "_update_EDSCR_Type_" then
      if let some F' ← unfoldDefinition? F then return ← hdeChain w F'
  return none

/-- `RegsSame q` for a register read or a step with an `RSDirect` lemma. -/
meta def rsPf (q : Expr) : MetaM (Option Expr) := do
  let q := q.consumeMData
  if q.isAppOfArity ``Sail.ConcurrencyInterfaceV1.PreSail.readReg 6 then
    return some (mkApp2 (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `rs_readReg)) (q.getArg! 4) (q.getArg! 5))
  if q.isAppOfArity ``ArmFull.readReg 2 then
    return some (mkApp2 (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `rs_readReg)) (q.getArg! 0) (q.getArg! 1))
  let some c := q.getAppFn.constName? | return none
  let nm := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `RSDirect ++ c
  unless (← getEnv).contains nm do return none
  return some (mkAppN (mkConst nm q.getAppFn.constLevels!) q.getAppArgs)

mutual
/-- A proof of a rule's hypothesis `∀ xs, ZLog q` (or `soloEvent e = true`). -/
meta partial def solve (T : Expr) : MetaM Expr := do
  forallTelescope T fun xs body => do
   do
    let body ← whnfR body
    let pf ←
      if body.isAppOfArity RL 5 then
        let a ← instantiateMVars (body.getArg! 1); let b ← instantiateMVars (body.getArg! 2)
        withMode (a, b) (build body.appArg! body.appFn!.appArg!)
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.EL0.NI 3 then
        let p ← instantiateMVars body.appArg!
        let α := (← toEStateM (← inferType p)).appArg!
        withMode (eNI, eNI) (build p α)
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OThrowOK 3 then
        throwOKPf (← instantiateMVars (body.getArg! 1)) (body.getArg! 2)
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ORS 2 then
        let a := body.getArg! 0; let b := body.getArg! 1
        if a == eE && b == eT then pure (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ors_ST)
        else if a == eT && b == eT then pure (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ors_TT)
        else if a == eF then pure (mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ors_F) b)
        else if a == eE && b == eE then pure (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ors_oel0S)
        else throwError "direct: no RS {a} {b}"
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OWS 5 then
        let a := body.getArg! 0; let b := body.getArg! 1
        let ty := body.getArg! 2; let r := body.getArg! 3; let v := body.getArg! 4
        if a == eF then
          let c := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_F) #[ty, b, r, v]
          let hty := (← whnfD (← inferType c)).bindingDomain!
          pure (mkApp c (← solve hty))
        else if b == eT && (a == eE || a == eT) then
          let c := mkAppN (mkConst (if a == eE then ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_ET
            else ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_TT)) #[ty, r, v]
          let hty := (← whnfD (← inferType c)).bindingDomain!
          let pf := mkApp c (← solve hty)
          if a == eE then mkAppM ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_S_of #[pf] else pure pf
        else if a == eE && b == eE then
          let pf0 ← do
            if r.isConstOf ``ArmFull.Register.PSTATE then
              let v' ← whnfR v
              if v'.isAppOf ``ArmFull.ProcState.mk then
                let some i := (getStructureFields (← getEnv) ``ArmFull.ProcState).idxOf? `EL
                  | throwError "direct: ProcState has no EL"
                let el := (v'.getArg! i).consumeMData
                let ok := el.isAppOfArity ``ArmFull.ProcState.EL 1 ||
                  (match el with | .proj ``ArmFull.ProcState _ _ => true | _ => false)
                unless ok do throwError "direct: a PSTATE write sets EL to {← ppExpr el}"
                let some j := (getStructureFields (← getEnv) ``ArmFull.ProcState).idxOf? `nRW
                  | throwError "direct: ProcState has no nRW"
                let rw := (v'.getArg! j).consumeMData
                let ok := rw.isAppOfArity ``ArmFull.ProcState.nRW 1 ||
                  (match rw with | .proj ``ArmFull.ProcState _ _ => true | _ => false)
                unless ok do throwError "direct: a PSTATE write sets nRW to {← ppExpr rw}"
              else throwError "direct: a PSTATE write of {← ppExpr v}"
              let mut c := mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_PSTATE) v
              for _ in [0:2] do
                let hty := (← whnfD (← inferType c)).bindingDomain!
                c := mkApp c (← solve hty)
              pure c
            else
              let r' ← whnfR r
              let banks : List (Name × Name × Name) := [
                (``ArmFull.Regs.ref_BitVec_64, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBank64, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_b64),
                (``ArmFull.Regs.ref_BitVec_128, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBank128, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_b128),
                (``ArmFull.Regs.ref_BitVec_32, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBank32Write, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_b32),
                (``ArmFull.Regs.ref_BitVec_2, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBank2, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_b2),
                (``ArmFull.Regs.ref_Int, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBankInt, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_bInt),
                (``ArmFull.Regs.ref_Bool, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBankBool, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_bBool),
                (``ArmFull.Regs.ref_Signal, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.inOriginBankSignal, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_bSignal)
              ]
              let mut found : Option Expr := none
              for (refNm, predNm, lemNm) in banks do
                if r'.isAppOfArity refNm 1 then
                  let k := r'.appArg!
                  let chk := mkApp (mkConst predNm) k
                  if ← isDefEq chk (mkConst ``Bool.false) then
                    let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false)) (← mkEq chk (mkConst ``Bool.false))
                    found := some (mkAppN (mkConst lemNm) #[k, v, h])
                    break
                  else if refNm == ``ArmFull.Regs.ref_Bool && k.isConstOf ``ArmFull.Bank_Bool.SPESampleInFlight && v.isConstOf ``Bool.false then
                    found := some (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_speIdle_false)
                    break
                  else
                    throwError "direct: write to origin-bank register {r}"
              match found with
              | some pf => pure pf
              | none =>
                let mut c := mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_EE_direct) #[ty, r, v]
                for _ in [0:10] do
                  let hty := (← whnfD (← inferType c)).bindingDomain!
                  let pf ← forallTelescope hty fun ys eqTy => do
                    let some (_, l, _) := eqTy.eq? | throwError "direct: ows_EE_direct non-eq"
                    unless ← isDefEq l eqTy.appArg! do
                      throwError "direct: write to non-direct register {r}"
                    mkLambdaFVars ys (← mkEqRefl l)
                  c := mkApp c pf
                pure c
          mkAppM ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ows_SS_of #[pf0]
        else throwError "direct: no OWS {a} {b}"
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OImp 2 then impPf (body.getArg! 0) (body.getArg! 1)
      else if body.isAppOf ``Eq then do
        let pf ← sideEq body
        noteUsed pf
        pure pf
      else if body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.MemReify 2 then
        buildMR body.appArg! (body.getArg! 0)
      else if body.isAppOf ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigPost then
        let some pf ← builderPost? (body.getArg! 1) | throwError "direct: no OrigPost for {body}"
        unless ← isDefEq (← inferType pf) body do throwError "direct: OrigPost mismatch {body}"
        pure pf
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

/-- `OThrowOK eE a e`: any throw from the entry predicate, else `e` is not an SEE error (by
evaluation, or by a handler hypothesis in context). -/
meta partial def throwOKPf (a e : Expr) : MetaM Expr := do
  if a == eE then return mkApp2 (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.othrowOK_E) eE e
  if a == eF then return mkApp2 (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.othrowOK_F) eE e
  let e ← instantiateMVars e
  let lhs := mkApp (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.seeErr) e
  let ty ← mkEq lhs (mkConst ``Bool.false)
  -- by evaluation: `isDefEq` is not used, it can claim this for a bound `e`
  let v ← withConfig (fun c => { c with zetaDelta := true }) (whnfD lhs)
  let h ← if v.isConstOf ``Bool.false then
      pure (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    else
      -- a handler hypothesis `IsSEE u = false` (or `seeErr x = false`) for this exception
      let mut found : Option Expr := none
      let ez ← zetaReduce e
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let dt ← instantiateMVars d.type
        let some (_, l, r) := dt.eq? | continue
        unless r.isConstOf ``Bool.false do continue
        let l ← zetaReduce l
        if l.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.EL0.seeErr 1 && l.appArg! == ez then
          found := some d.toExpr; break
        if l.isAppOfArity ``ArmFull.Functions.IsSEE 1 && ez.isAppOfArity ``Sail.Error.User 2 &&
            ez.appArg! == l.appArg! then
          found := some d.toExpr; break
      match found with
      | some h => pure h
      | none => throwError "direct: a throw of a possibly-SEE error {← ppExpr e} outside the entry"
  return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.othrowOK_N) #[eE, a, e, ← mkExpectedTypeHint h ty]

/-- Apply lemma `lem` to the goal `ZLog α t`; solve its remaining hypotheses. -/
meta partial def applyLem (lem : Name) (t α : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (mvs, _, concl) ← forallMetaTelescope (← inferType c)
  let ok ← tryCatchRuntimeEx
    (try
      let mut ok := true
      for mv in mvs do
        unless ← closedArg mv do ok := false
      pure (ok && (← isDefEq concl (← rl α t)))
    catch _ => pure false)
    (fun ex => throwError m!"in {lem} at {t.getAppFn}: {ex.toMessageData}")
  unless ok do return none
  for mv in mvs do
    let ty ← instantiateMVars (← mv.mvarId!.getType)
    if !(← mv.mvarId!.isAssigned) && (ty.isConstOf ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OPred || (ty.isArrow && ty.bindingDomain!.isConstOf ``IsaWitness.Std.Kit.Closure.St)) then
      mv.mvarId!.assign (← getMode).1
  for mv in mvs do
    let ty ← instantiateMVars (← mv.mvarId!.getType)
    if ty.isAppOf ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigPost then
      unless ← mv.mvarId!.isAssigned do mv.mvarId!.assign (← solve ty)
  for mv in mvs do
    let mid := mv.mvarId!
    unless ← mid.isAssigned do
      mid.assign (← solve (← instantiateMVars (← mid.getType)))
  instantiateMVars (mkAppN c mvs)

/-- `fun a => proof of ZLog β (k (f a))`, for `f : γ → _`. -/
meta partial def buildFun (f γ β : Expr) (k : Expr → Expr) : MetaM Expr := do
  -- a continuation that ignores its argument: build its body once, closed (no instantiate or
  -- abstract per step, which is quadratic on the long bind chains of the reset functions)
  if let .lam nm _ body bi := f then
    if !body.hasLooseBVars then
      return .lam nm γ (← build (k body) β) bi
  withLocalDeclD `a γ fun a => do
    if ← isProp γ then branchHyps.modify (·.insert a.fvarId!)
    mkLambdaFVars #[a] (← build (k (f.beta #[a])) β)

/-- A proof of `ZLog α t`, memoized: Sail bodies share subterms (a DAG), and walking them
as trees is exponential on the reset functions. A key holds the free variables it needs, so a
hit is in scope. -/
meta partial def build (t α : Expr) : MetaM Expr := do
  let (a, b) ← getMode
  let key := mkApp3 (mkConst `mode) a b t
  if !(← preciseRef.get) then
    if let some pf := (← buildCache.get).get? (key, α) then return pf
    let pf ← buildUni t α
    let bh ← branchHyps.get
    unless (← hypNoCacheRef.get) && !bh.isEmpty && pf.hasAnyFVar bh.contains do
      buildCache.modify (·.insert (key, α) pf)
    return pf
  if let some pf := (← buildCache.get).get? (key, α) then
    let deps := ((← depsCache.get).get? (key, α)).getD #[]
    let lctx ← getLCtx
    if deps.all lctx.contains then
      usedRef.modify fun u => deps.foldl (fun u f => if u.contains f then u else u.push f) u
      return pf
  let outer ← usedRef.get
  usedRef.set #[]
  let pf ← try buildUni t α
    catch ex => do usedRef.set outer; throw ex
  let deps ← usedRef.get
  buildCache.modify (·.insert (key, α) pf)
  unless deps.isEmpty do depsCache.modify (·.insert (key, α) deps)
  usedRef.set (deps.foldl (fun u f => if u.contains f then u else u.push f) outer)
  return pf

/-- Heads proved only by the generic rules (`ZP A A`): in a mixed mode they are proved in a
uniform one and weakened. -/
meta partial def uniOnly (t : Expr) : MetaM Bool := do
  let t ← whnfCore t.consumeMData
  let some n := t.getAppFn.constName? | return false
  return [``Functor.map, ``EStateM.map, ``dite, ``ExceptT.run, ``ForIn.forIn, ``List.forM,
    ``IntRange.forIn'.loop, ``WellFounded.Nat.fix, ``ArmFull.sailUntilFuelM,
    ``ArmFull.sailWhileFuelM, ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run,
    ``ArmFull.SailME.run, ``Eq.ndrec_symm].contains n

/-- `buildCore`, through a uniform mode for the generic rules in a mixed mode. -/
meta partial def buildUni (t α : Expr) : MetaM Expr := do
  let (a, b) ← getMode
  if a == b || !(← uniOnly t) then return ← buildCore t α
  let mut err : Option Exception := none
  for m in [(a, a), (eT, eT)] do
    if m.1 == eF || !(impB a m.1 && impB m.2 b) then continue
    try
      let pf ← withMode m (build t α)
      return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_weaken)
        #[eE, a, m.1, b, m.2, α, t, pf, ← impPf a m.1, ← impPf m.2 b]
    catch ex => if err.isNone then err := some ex
  match err with
  | some ex => throw ex
  | none => throwError "direct: no uniform mode for {(← ppExpr a)} {(← ppExpr b)}"

/-- `EDSCR_read () >>= fun w => …EDSCR_write (F w)…`, a read-modify-write that keeps `EDSCR.HDE`
(`EdscrRMW.lean`; active when it is imported): the write directly, followed by `k`, or after a
step `q` that keeps the registers. -/
meta partial def edscrRMW? (t α : Expr) : MetaM (Option Expr) := do
  unless (← getEnv).contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_edscr_rmw) do return none
  let (ma, mb) ← getMode
  unless ma == eE do return none
  let as := t.getAppArgs
  unless as[4]!.consumeMData.isAppOfArity ``ArmFull.Functions.EDSCR_read 1 do return none
  let .lam wn wty gb _ := as[5]!.consumeMData | return none
  let post := fun (pf : Expr) => do
    if mb == eE then return pf
    mkAppM (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_weaken) #[t, pf, ← impPf eE eE, ← impPf eE mb]
  withLocalDeclD wn wty fun w => do
    let B := zetaHead (gb.instantiate1 w)
    if B.isAppOfArity ``ArmFull.Functions.EDSCR_write 1 then
      let some hw ← hdeChain w B.appArg! | return none
      let f ← mkLambdaFVars #[w] B.appArg!
      let hf ← mkLambdaFVars #[w] hw
      let hmr ← buildMR t α
      return some (← post (mkAppN (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_edscr_rmw)) #[eE, f, hf, hmr]))
    unless B.isAppOfArity ``Bind.bind 6 do return none
    let bs := B.getAppArgs
    let p := zetaHead bs[4]!
    if p.isAppOfArity ``ArmFull.Functions.EDSCR_write 1 then
      let k := bs[5]!
      if k.containsFVar w.fvarId! then return none
      let some hw ← hdeChain w p.appArg! | return none
      let f ← mkLambdaFVars #[w] p.appArg!
      let hf ← mkLambdaFVars #[w] hw
      let hmr ← buildMR t α
      let hk ← buildFun k bs[2]! bs[3]! id
      return some (mkAppN (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_edscr_rmw_k)) #[eE, mb, bs[3]!, f, hf, k, hmr, hk])
    if p.containsFVar w.fvarId! then return none
    let .lam xn xty xb _ := bs[5]!.consumeMData | return none
    let some hqr ← rsPf p | return none
    withLocalDeclD xn xty fun x => do
      let W := zetaHead (xb.instantiate1 x)
      -- the write, possibly followed by `k`
      let (F, k?) ←
        if W.isAppOfArity ``ArmFull.Functions.EDSCR_write 1 then pure (W.appArg!, none)
        else if W.isAppOfArity ``Bind.bind 6 &&
            (zetaHead (W.getArg! 4)).isAppOfArity ``ArmFull.Functions.EDSCR_write 1 then
          pure ((zetaHead (W.getArg! 4)).appArg!, some (W.getArg! 5, W.getArg! 3))
        else return none
      let some hw ← hdeChain w F | return none
      let f ← mkLambdaFVars #[w, x] F
      let hf ← mkLambdaFVars #[w, x] hw
      let hq ← withMode (eE, eE) (build p bs[2]!)
      let hmr ← buildMR t α
      match k? with
      | none =>
        return some (← post (mkAppN (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_edscr_rmw_mid))
          #[eE, bs[2]!, p, hq, hqr, f, hf, hmr]))
      | some (k, β) =>
        if k.containsFVar w.fvarId! || k.containsFVar x.fvarId! then return none
        let hk ← buildFun k (mkConst ``Unit) β id
        return some (mkAppN (mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ `origS_edscr_rmw_mid_k))
          #[eE, mb, bs[2]!, β, p, hq, hqr, f, hf, k, hmr, hk])

/-- `build` without the cache. -/
meta partial def buildCore (t α : Expr) : MetaM Expr := do
  if (← getMode).1 == eNI then return ← buildNI t α
  let t := t.consumeMData
  if let .letE n ty v b _ := t then
    return ← tryCatchRuntimeEx (buildLet n ty v b α)
      (fun ex => throwError m!"[let {n}] {ex.toMessageData}")
  if let .app (.lam n ty b _) v := t then return ← buildLet n ty v b α
  let t ← whnfCore t
  if t.isAppOfArity ``ExceptT.run 4 then return ← buildRun t α
  if t.getAppFn.isFVar then
    if let some pf ← fromLocal t then return pf
    if let some v ← t.getAppFn.fvarId!.getValue? then
      return ← build (mkAppN v t.getAppArgs).headBeta α
  let some n := t.getAppFn.constName? | failHead t
  if n == ``Bind.bind && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    if let some pf ← edscrRMW? t α then return pf
    if (as[4]!.consumeMData.isAppOf ``ArmFull.assert ||
        as[4]!.consumeMData.isAppOf ``Sail.ConcurrencyInterfaceV1.PreSail.assert) then
      let saved ← buildCache.get
      let r ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_assert_bind_gen t α
      buildCache.set saved
      if let some pf := r then return pf
    if isReadPSTATE as[4]! then
      if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_readPSTATE_bind t α then
        return pf
    if isReadIdle as[4]! && (← getMode).1 != eF then
      if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_readIdle_bind_gen t α then
        return pf
    -- `EL0/Spe.lean` proves the specialised rule (profiling is off from `EL0`)
    if isSpeEnabled as[4]! && (← getMode).1 == eE &&
        (← getEnv).contains `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_speOff_bind then
      if let some pf ← applyLem `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_speOff_bind t α then
        return pf
    if (← getMode).1 == eE then
      let p0 := as[4]!.consumeMData
      if p0.isAppOfArity ``ArmFull.Functions.IsFeatureImplemented 1 then
        let fArg := p0.appArg!.consumeMData
        let featRules : List (Name × Name) := [
          (``ArmFull.Feature.FEAT_RME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noRme_bind),
          (``ArmFull.Feature.FEAT_LS64, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noLS64_bind),
          (``ArmFull.Feature.FEAT_THE, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noTHE_bind),
          (``ArmFull.Feature.FEAT_TME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noTME_bind),
          (``ArmFull.Feature.FEAT_MTE2, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noMTE2_bind),
          (``ArmFull.Feature.FEAT_SME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noSME_bind),
          (``ArmFull.Feature.FEAT_SME2, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noSME2_bind),
          (``ArmFull.Feature.FEAT_GCS, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noGCS_bind),
          (``ArmFull.Feature.FEAT_MOPS, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noMOPS_bind),
          (``ArmFull.Feature.FEAT_LS64_V, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noLS64_V_bind),
          (``ArmFull.Feature.FEAT_LS64_ACCDATA, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_noLS64_ACCDATA_bind)
        ]
        for (fnm, rnm) in featRules do
          if fArg.isConstOf fnm then
            if let some pf ← applyLem rnm t α then return pf
      let haveRules : List (Name × Name) := [
        (``ArmFull.Functions.HaveRME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveRME_bind),
        (``ArmFull.Functions.HaveTME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveTME_bind_gen),
        (``ArmFull.Functions.HaveMTE2Ext, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveMTE2Ext_bind),
        (``ArmFull.Functions.HaveSME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveSME_bind),
        (``ArmFull.Functions.HaveSME2, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveSME2_bind),
        (``ArmFull.Functions.HaveGCS, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveGCS_bind),
        (``ArmFull.Functions.HaveFeatMOPS, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveFeatMOPS_bind),
        (``ArmFull.Functions.HaveTHExt, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveTHExt_bind),
        (``ArmFull.Functions.HaveFeatLS64, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveFeatLS64_bind),
        (``ArmFull.Functions.HaveFeatLS64_V, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveFeatLS64_V_bind),
        (``ArmFull.Functions.HaveFeatLS64_ACCDATA, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveFeatLS64_ACCDATA_bind),
        (``ArmFull.Functions.HaveRME, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveRME_bind),
        (``ArmFull.Functions.HaveGCS, ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_haveGCS_bind)
      ]
      for (hnm, rnm) in haveRules do
        if p0.isAppOfArity hnm 1 then
          if let some pf ← applyLem rnm t α then return pf
    -- the fetch rule (`Spine.lean`: `__FetchInstr` returns the A64 encoding from `OEL0`)
    if as[4]!.consumeMData.getAppFn.isConstOf ``ArmFull.Functions.__FetchInstr &&
        (← getMode).1 == eE then
      if (← getEnv).contains `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_fetch_bind then
       if let some pf ← (try applyLem `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_fetch_bind t α catch _ => pure none) then
        return pf
    if (← builderPost? as[4]!).isSome then
      let saved ← buildCache.get
      let r ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind_post_gen t α
      buildCache.set saved
      if let some pf := r then return pf
    if false then
      if let some (τ, hpost) ← postPf as[4]! then
        let saved ← buildCache.get
        let Q ← withLocalDeclD `a as[2]! fun a => do
          mkLambdaFVars #[a] (← mkEq (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) a) τ)
        let (ma, mc) ← getMode
        let hp ← withMode (ma, ma) (build as[4]! as[2]!)
        let hk ← withLocalDeclD `a as[2]! fun a => do
          withLocalDeclD `h (Q.beta #[a]) fun h => do
            mkLambdaFVars #[a, h] (← build (as[5]!.beta #[a]) as[3]!)
        buildCache.set saved
        return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind_post_gen)
          #[mc, as[2]!, as[3]!, as[4]!, as[5]!, Q, hpost, hp, hk]
      if (← sideLog.get).size < 20 then
        sideLog.modify (·.push (f!"[post none] " ++ (← ppExpr as[4]!)))
    return ← bindStrat as α
  if (n == ``Functor.map || n == ``EStateM.map) && t.getAppNumArgs == 6 then
    let as := t.getAppArgs
    let hp ← build as[5]! as[2]!
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.mapG)
      ((← closArgs) ++ #[as[2]!, as[3]!, as[4]!, as[5]!, hp])
  if n == ``Pure.pure && t.getAppNumArgs == 4 then
    if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_pure t α then return pf
    throwError "direct: pure in mode {← ppExpr (← getMode).1} {← ppExpr (← getMode).2}"
  if n == ``EStateM.tryCatch then
    if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_tryCatch t α then return pf
  if n == ``ArmFull.sailTryCatch && t.getAppNumArgs == 3 then
    if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_sailTryCatch t α then return pf
  if let some pf ← buildDirect n t α then return pf
  if n == ``ArmFull.Functions.AArch64_TranslateAddress && t.getAppNumArgs == 4 then
    let dcLem := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen.ArmFull.Functions.AArch64_TranslateAddress_dc
    if (← getEnv).contains dcLem && (← getMode).1 == eE then
      let acc := t.getArg! 1
      if (← okDescPf ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.accDcB' acc).isSome then
        if let some pf ← (try withMode (eE, eE) (applyLem dcLem t α) catch _ => pure none) then
          if (← getMode).2 == eE then return pf
          return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_weaken)
            #[eE, eE, eE, (← getMode).2, eE, α, t, pf, ← impPf eE eE, ← impPf eE (← getMode).2]
  if let some pf ← calleePf n t α then return pf
  for (h, lem) in leafLemmas do
    if h == n then
      if let some pf ← (try applyLem lem t α catch _ => pure none) then return pf
  buildSplitting t α id

/-- A callee's lemma in a mode that implies the goal's, weakened. -/
meta partial def calleePf (n : Name) (t α : Expr) : MetaM (Option Expr) := do
  let m ← getMode
  for m' in modesFor m do
    let nm := modePfx m' ++ n
    if let some ci := (← getEnv).find? nm then
      let k ← forallTelescope ci.type fun xs _ => pure xs.size
      let pf? ← if t.getAppNumArgs == k then
          pure (some (mkAppN (mkConst nm t.getAppFn.constLevels!) t.getAppArgs))
        else if t.getAppNumArgs < k then
          -- the lemma also takes the descriptor hypotheses of its parameters
          withMode m' (applyLem nm t α)
        else pure none
      if let some pf := pf? then
        if m' == m then return some pf
        return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_weaken)
          #[eE, m.1, m'.1, m.2, m'.2, α, t, pf, ← impPf m.1 m'.1, ← impPf m'.2 m.2])
  -- anywhere lemma on demand when called in OTT mode
  if n.getPrefix == `ArmFull.Functions && m.1 == eT && m.2 == eT then
    if ← (← ensureRef.get) n (eT, eT) then
      let nm := modePfx (eT, eT) ++ n
      return some (mkAppN (mkConst nm t.getAppFn.constLevels!) t.getAppArgs)
  -- a no-return lemma, proved on demand (it is tried eagerly only where keep fails)
  if n.getPrefix == `ArmFull.Functions && impB m.1 eT then
    if ← (← ensureRef.get) n (eT, eF) then
      let nm := modePfx (eT, eF) ++ n
      let pf := mkAppN (mkConst nm t.getAppFn.constLevels!) t.getAppArgs
      return some (mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_weaken)
        #[eE, m.1, eT, m.2, eF, α, t, pf, ← impPf m.1 eT, ← impPf eF m.2])
  return none

/-- The head constant of `p` has a no-return lemma. -/
meta partial def noRetHead (p : Expr) : MetaM Bool := do
  let some n := p.consumeMData.getAppFn.constName? | return false
  return (← getEnv).contains (modePfx (eT, eF) ++ n) &&
    !(← getEnv).contains (modePfx (eE, eE) ++ n)

/-- `p >>= f` in mode `(A, C)`: through `A` (the usual case); from EL0 to anywhere, through any
state; or `p` does not return. -/
meta partial def bindStrat (as : Array Expr) (α : Expr) : MetaM Expr := do
  let (a, c) ← getMode
  let p := as[4]!; let f := as[5]!
  let via (b : Expr) : MetaM Expr := do
    let hp ← withMode (a, b) (build p as[2]!)
    let hf ← withMode (b, c) (buildFun f as[2]! as[3]! id)
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind) #[eE, a, c, b, as[2]!, as[3]!, p, f, hp, hf]
  let noRet : MetaM Expr := do
    let hp ← withMode (a, eF) (build p as[2]!)
    let hmrf ← withLocalDeclD `a as[2]! fun av => do mkLambdaFVars #[av] (← buildMR (f.beta #[av]) as[3]!)
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind_noret) #[eE, a, c, as[2]!, as[3]!, p, f, hp, hmrf]
  if a != eF && (← noRetHead p) then
    try return ← noRet catch _ => pure ()
  let saved ← buildCache.get
  try via a
  catch ex =>
    if a == eE && c == eT then
      buildCache.set saved
      try return ← via eT catch _ => pure ()
    -- only a call can be a no-return step (its lemma is proved once, on demand)
    let isCall := match p.consumeMData.getAppFn.constName? with
      | some n => n.getPrefix == `ArmFull.Functions
      | none => false
    if a != eF && isCall then
      buildCache.set saved
      try return ← noRet catch _ => pure ()
    throw ex

/-- `let x := v; b` (Sail's join points are lets of functions): kept as a let, so a join point
used by several branches is proved once, as the local hypothesis `hx : ∀ ys, ZLog β (x ys)`
that `fromLocal` applies; substituting it instead is exponential on the reset functions. -/
meta partial def buildLet (n : Name) (ty v b α : Expr) : MetaM Expr := do
  withLetDecl n ty v fun x => do
    let body := b.instantiate1 x
    let jp? ← forallTelescope ty fun ys r => do
      try
        let β := (← toEStateM r).appArg!
        let hty ← mkForallFVars ys (← rl β (mkAppN x ys))
        let hpf ← mkLambdaFVars ys (← build (mkAppN v ys).headBeta β)
        pure (some (hty, hpf))
      catch _ => pure none
    let jp? ← pure jp?
    match jp? with
    | some (hty, hpf) =>
      withLetDecl (n.appendAfter "_rl") hty hpf fun h => do
        mkLetFVars #[x, h] (← build body α)
    | none => mkLetFVars #[x] (← build body α)

/-- A local hypothesis `ih : ∀ ys, ZLog β (h ys)` for `t = h as` (the recursive call of
well-founded recursion). -/
meta partial def fromLocal (t : Expr) : MetaM (Option Expr) := do
  let h := t.getAppFn; let as := t.getAppArgs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ok ← forallTelescope d.type fun ys body => do
      let body ← whnfR (← instantiateMVars body).headBeta
      let (a, b) ← getMode
      if a == eNI then
        if !body.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.EL0.NI 3 then return false
      else
        if !body.isAppOfArity RL 5 then return false
        unless body.getArg! 1 == a && body.getArg! 2 == b do return false
      let u := body.appArg!
      return u.getAppFn == h && u.getAppArgs == ys && ys.size == as.size
    if ok then return some (mkAppN d.toExpr as)
  return none

/-- Rules built from the arguments of `t`, without unification. -/
meta partial def buildDirect (n : Name) (t α : Expr) : MetaM (Option Expr) := do
  let as := t.getAppArgs; let k := as.size
  let c := fun (l : Name) => mkConst (`IsaWitness.Std.MemModel.Bridge.EL0 ++ l)
  let cv := fun (l : Name) => mkConst (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins ++ l)
  if (n == ``Sail.ConcurrencyInterfaceV1.PreSail.readReg && k == 6) ||
      (n == ``ArmFull.readReg && k == 2) then
    return ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_readReg t α
  if (n == ``Sail.ConcurrencyInterfaceV1.PreSail.writeReg && k == 7) ||
      (n == ``ArmFull.writeReg && k == 3) then
    return ← applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_writeReg_ows t α
  if n == ``EStateM.throw && k == 4 then
    let (ma, mb) ← getMode
    return some (mkAppN (cv `origS_throw) #[eE, ma, mb, α, as[3]!, ← throwOKPf ma as[3]!])
  if n == ``ite && k == 5 then
    let hp ← withLocalDeclD `hc as[1]! fun h => do
      branchHyps.modify (·.insert h.fvarId!)
      mkLambdaFVars #[h] (← bScope (build as[3]! α))
    let hq ← withLocalDeclD `hc (mkNot as[1]!) fun h => do
      branchHyps.modify (·.insert h.fvarId!)
      mkLambdaFVars #[h] (← bScope (build as[4]! α))
    let (ma, mb) ← getMode
    return some (mkAppN (cv `origS_ite_gen) #[eE, ma, mb, α, as[1]!, as[2]!, as[3]!, as[4]!, hp, hq])
  if n == ``dite && k == 5 then
    let hp ← bScope (buildFun as[3]! as[1]! α id)
    let hq ← bScope (buildFun as[4]! (mkNot as[1]!) α id)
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
  if noUnfold.contains n || (n.getPrefix == `ArmFull.Functions && !n.isInternal &&
      !(n.toString.endsWith "_unary") && !(inlineOK.contains n)) then
    if let some pf ← falsePf then
      let (ma, mb) ← getMode
      if ma == eNI then
        return ← mkAppOptM ``IsaWitness.Std.MemModel.Bridge.EL0.ni_false #[none, none, some (wrap t), some pf]
      return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_false) #[eE, ma, mb, α, wrap t, ← buildMR (wrap t) α, pf]
  if noUnfold.contains n then throwError "direct: no rule applies to {n}"
  if n.getPrefix == `ArmFull.Functions && !n.isInternal && !(n.toString.endsWith "_unary")
      && !(inlineOK.contains n) then
    if (← sideLog.get).size < 3 then
      let g ← mkFreshExprMVar (mkConst ``False)
      sideLog.modify (·.push (f!"[callee {n}] " ++ (← ppGoal g.mvarId!)))
    throwError "direct: callee {n} not proved"
  if let some t' ← unfoldDefinition? t then
    let t'' ← whnfCore t'
    if t''.getAppFn.isLambda || t''.getAppFn.isFVar then
      throwError "direct: unfolding {n} gives a raw state function"
    return ← tryCatchRuntimeEx (build (wrap t') α)
      (fun ex => throwError m!"{n} > {ex.toMessageData}")
  failHead t

/-- `NI t` (the no-inl pass): `t` an early-return block's run, or an `M` throw used at an
`ExceptT` type. -/
meta partial def buildNI (t α : Expr) : MetaM Expr := do
  if t.getAppFn.isFVar then
    if let some pf ← fromLocal t then return pf
    if let some v ← t.getAppFn.fvarId!.getValue? then
      return ← build (mkAppN v t.getAppArgs).headBeta α
  if t.isAppOfArity ``ExceptT.run 4 then
    let ta := t.getAppArgs
    let run := t.getAppFn
    let x ← whnfCore ta[3]!
    let wrap := fun (y : Expr) => mkAppN run #[ta[0]!, ta[1]!, ta[2]!, y]
    let t' := wrap x
    if x.getAppFn.isFVar then
      if let some pf ← fromLocal x then return pf
    let some n := x.getAppFn.constName? | failHead x
    for (h, lem) in niRunLemmas do
      if h == n then
        if let some pf ← (try applyLem lem t' α catch _ => pure none) then return pf
    if mThrows.contains n || n == ``EStateM.throw then
      if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throwM t' α then return pf
    return ← buildSplitting x α wrap
  let some n := t.getAppFn.constName? | failHead t
  if mThrows.contains n || n == ``EStateM.throw then
    if let some pf ← applyLem ``IsaWitness.Std.MemModel.Bridge.EL0.ni_throwM t α then return pf
  buildSplitting t α id

/-- `ZLog α (ExceptT.run x)`: the rules of the `ExceptT` layer, by the head of `x`. -/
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
      let r ← try applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_assert_bindE t α
        catch ex => do logInfo m!"assertE hook threw: {(← ex.toMessageData.toString).take 600}"; pure none
      buildCache.set saved
      if let some pf := r then return pf
    if (as[4]!.find? isReadPSTATE).isSome && as[4]!.getAppNumArgs ≤ 8 then
      let r ← try applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_readPSTATE_bindE t α
        catch _ => pure none
      if let some pf := r then return pf
    if (← whnfR as[2]!).isConstOf ``ArmFull.AccessDescriptor then
      let saved ← buildCache.get
      let r ← try applyLem ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind_postE_gen t α
        catch _ => pure none
      buildCache.set saved
      if let some pf := r then return pf
      if let some (τ, hpost) ← (pure none : MetaM (Option (Expr × Expr))) then
        let saved ← buildCache.get
        let desc := mkConst ``ArmFull.AccessDescriptor
        let Q ← withLocalDeclD `a desc fun a => do
          mkLambdaFVars #[a] (← mkEq (mkApp (mkConst ``ArmFull.AccessDescriptor.acctype) a) τ)
        let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
        let runOf := fun (γ y : Expr) => mkAppN run #[ε, m, γ, y]
        let (ma, mc) ← getMode
        let hx ← withMode (ma, ma) (build (runOf as[2]! as[4]!) (exc as[2]!))
        let hf ← withLocalDeclD `a desc fun a => do
          withLocalDeclD `h (Q.beta #[a]) fun h => do
            mkLambdaFVars #[a, h] (← build (runOf as[3]! (as[5]!.beta #[a])) (exc as[3]!))
        buildCache.set saved
        let hB ← solve (mkApp2 (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.ORS) ma mc)
        return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_bind_postE_gen)
          #[mc, ε, as[2]!, as[3]!, as[4]!, as[5]!, Q, hpost, hx, hf, hB]
      if (← sideLog.get).size < 20 then
        sideLog.modify (·.push (f!"[postE none] " ++ (← ppExpr as[4]!)))
    let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
    let runOf := fun (γ y : Expr) => mkAppN run #[ε, m, γ, y]
    let hp ← build (runOf as[2]! as[4]!) (exc as[2]!)
    let hf ← buildFun as[5]! as[2]! (exc as[3]!) (runOf as[3]!)
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.bindE)
      ((← closArgs) ++ #[ε, as[2]!, as[3]!, as[4]!, as[5]!, hp, hf])
  if n == ``Pure.pure && x.getAppNumArgs == 4 then
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.pureE)
      ((← closArgs) ++ #[ε, ta[2]!, x.appArg!])
  let exc := fun (γ : Expr) => mkApp2 (mkConst ``Except [Level.zero, Level.zero]) ε γ
  let runOf := fun (y : Expr) => mkAppN run #[ε, m, ta[2]!, y]
  let xa := x.getAppArgs
  if n == ``ite && xa.size == 5 then
    let hp ← withLocalDeclD `hc xa[1]! fun h => do
      branchHyps.modify (·.insert h.fvarId!)
      mkLambdaFVars #[h] (← bScope (build (runOf xa[3]!) (exc ta[2]!)))
    let hq ← withLocalDeclD `hc (mkNot xa[1]!) fun h => do
      branchHyps.modify (·.insert h.fvarId!)
      mkLambdaFVars #[h] (← bScope (build (runOf xa[4]!) (exc ta[2]!)))
    let (ma, mb) ← getMode
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.origS_iteE)
      #[eE, ma, mb, ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq]
  if n == ``dite && xa.size == 5 then
    let hp ← buildFun xa[3]! xa[1]! (exc ta[2]!) runOf
    let hq ← buildFun xa[4]! (mkNot xa[1]!) (exc ta[2]!) runOf
    return mkAppN (mkConst ``IsaWitness.Std.MemModel.Bridge.EL0.diteE)
      ((← closArgs) ++ #[ε, ta[2]!, xa[1]!, xa[2]!, xa[3]!, xa[4]!, hp, hq])
  let t := wrap x
  for (h, lem) in runLemmas do
    if h == n then
      if let some pf ← applyLem lem t α then return pf
  -- an `M` computation used as an `ExceptT` one (`ExceptT ε M β` unfolds to `M (Except ε β)`)
  if mThrows.contains n then return ← build x α
  buildSplitting x α wrap

/-- Matcher without overlapping patterns: the matcher itself at motive
`fun ds => ZLog α (wrap (matcher params motive ds alts))`, applied to the alternatives'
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
      let isGen :=
        if ty.isAppOf ``And then true
        else match ty.eq? with
          | some (_, l, _) =>
            l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 ||
            l.isAppOfArity ``ArmFull.Functions.IsSEE 1
          | none => false
      if isGen && dfv.any (fun x => ty.containsFVar x.fvarId!) then
        gens := gens.push decl.toExpr
  let gTys ← gens.mapM fun g => do instantiateMVars (← inferType g)
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    let mut body ← rl α (wrap' (mkAppN (mkConst n lvls) (params ++ #[motive] ++ ds ++ alts)))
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
    mkLambdaFVars ds (← rl α (wrap' (mkAppN e.getAppFn (params ++ #[motive] ++ minors ++ ds))))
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
      let isGen :=
        if ty.isAppOf ``And then true
        else match ty.eq? with
          | some (_, l, _) =>
            l.isAppOfArity ``ArmFull.AccessDescriptor.acctype 1 ||
            l.isAppOfArity ``ArmFull.Functions.IsSEE 1
          | none => false
      if isGen && dfv.any (fun x => ty.containsFVar x.fvarId!) then
        gens := gens.push decl.toExpr
  let gTys ← gens.mapM inferType
  let motive' ← forallTelescope (← inferType motive) fun ds _ => do
    let mut body ← rl α (wrap' (mk ds))
    for gTy in gTys.reverse do
      body := mkForall `hg .default ((← instantiateMVars gTy).replaceFVars discrs ds) body
    mkLambdaFVars ds body
  let sApp := mkAppN (mkConst eqns.splitterName lvls') (params ++ #[motive'] ++ discrs)
  let altTys ← forallBoundedTelescope (← inferType sApp) na fun hs _ => hs.mapM inferType
  let lam ← withLocalDeclD `y (← inferType e) fun y => do
    mkLambdaFVars #[y] (← rl α (wrap (mkAppN y extra)))
  let mut pfs := #[]
  for i in [0:na] do
    pfs := pfs.push (← forallBoundedTelescope altTys[i]! (some eqns.splitterMatchInfo.altNumParams[i]!)
        fun fs0 body0 => do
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

/-- `∀ xs, (okDescb xs[i] = true)… → ZLog α (f xs)` and its proof term, built for `f`,
with the hypotheses at the positions `pre`. Also the parameter positions of the
access-descriptor variables of failed side conditions. -/
meta def proveFnWith (f : Name) (pre : Array (Nat × Name)) :
    MetaM (List Name × Expr × Expr × Array (Nat × Name)) := do
  let ci ← getConstInfo f
  let lps := ci.levelParams.map mkLevelParam
  forallTelescope ci.type fun xs rty => do
    let α := (← toEStateM rty).appArg!
    let app := mkAppN (mkConst f lps) xs
    let hyps := pre.filterMap fun (i, pn) => xs[i]?.map (·, pn)
    let decls := hyps.mapIdx fun j (x, pn) =>
      (Name.mkSimple s!"hpre{j}", fun (_ : Array Expr) => mkEq
        (mkApp (mkConst pn) x) (mkConst ``Bool.true))
    withLocalDeclsD decls fun hs => do
      needPre.set #[]
      let some body ← withTransparency .all (unfoldDefinition? app)
        | throwError "direct: cannot unfold {f}"
      let pf ← build body α
      let need ← needPre.get
      let mut idxs : Array (Nat × Name) := #[]
      for i in [0:xs.size] do
        for (fv, pn) in need do
          if fv == xs[i]!.fvarId! && !idxs.contains (i, pn) then
            idxs := idxs.push (i, pn)
      let lbl := fun (st : String) (x : MetaM Expr) =>
        tryCatchRuntimeEx x (fun ex => throwError m!"[{st}] {ex.toMessageData}")
      let pf ← lbl "instantiate" (instantiateMVars pf)
      let ty ← lbl "type" (mkForallFVars (xs ++ hs) (← rl α app))
      return (ci.levelParams, ty, ← lbl "abstract" (mkLambdaFVars (xs ++ hs) pf), idxs)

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
    pre := (pre ++ extra).qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.toString < b.2.toString))
  throwError "direct: preconditions for {f} did not settle"

/-- Prove `f`'s lemma in mode `m` now, keeping the caller's generator state. -/
meta def ensureLemma (f : Name) (m : Expr × Expr) : MetaM Bool := do
  let nm := modePfx m ++ f
  if (← getEnv).contains nm then return true
  if (← triedRef.get).contains nm then return false
  triedRef.modify (·.insert nm)
  let c ← buildCache.get; let np ← needPre.get; let old ← modeRef.get
  let dc ← depsCache.get; let ur ← usedRef.get
  let r ← (try
      let (lps, ty, pf) ← withMode m (proveFn f)
      pure (some (lps, ty, pf))
    catch _ => pure none)
  -- a cached proof that leaked a branch hypothesis: once more with a branch-scoped cache
  let r ← match r with
    | some (_, ty, pf) =>
      if (← instantiateMVars pf).hasFVar || (← instantiateMVars ty).hasFVar then
        let p0 ← preciseRef.get
        buildCache.set {}; depsCache.set {}; usedRef.set #[]
        preciseRef.set true
        let r2 ← (try
            let (lps, ty, pf) ← withMode m (proveFn f)
            pure (some (lps, ty, pf))
          catch _ => pure none)
        preciseRef.set p0
        pure r2
      else pure r
    | none => pure none
  buildCache.set c; needPre.set np; modeRef.set old; depsCache.set dc; usedRef.set ur
  let some (lps, ty, pf) := r | return false
  if (← instantiateMVars pf).hasFVar || (← instantiateMVars ty).hasFVar then return false
  let env0 ← getEnv
  try
    addDecl (.thmDecl { name := nm, levelParams := lps, type := ty, value := pf })
    return true
  catch _ =>
    setEnv env0
    return false

/-- Heartbeat budget (in thousands) per function. -/
meta def fnHeartbeats : Nat := 400000

/-- Length of a failure reason in the report. -/
meta def msgLen : Nat := 600

/-- A heartbeat multiplier for every function (`#z_hb`), for probing one function. -/
meta initialize hbOverride : IO.Ref (Option Nat) ← IO.mkRef none

/-- Report failures as warnings (probes), not errors. -/
meta initialize softRef : IO.Ref Bool ← IO.mkRef false

elab "#o_soft" : command => softRef.set true


/-- `proveIn`, once. -/
meta def proveIn1 (f : Name) (m : Expr × Expr) (hb : Nat := fnHeartbeats) :
    CommandElabM (Option String × Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  buildCache.set {}; depsCache.set {}; usedRef.set #[]; branchHyps.set {}
  let r ← liftTermElabM <|
    (fun x => tryCatchRuntimeEx (Except.ok <$> x) (fun ex => pure (Except.error ex))) <|
    withTheReader Core.Context
      (fun c => { c with maxHeartbeats := hb * 1000, initHeartbeats := 0 }) <|
    withCurrHeartbeats (withConfig (fun c => { c with zetaDelta := false })
      (withMode m (proveFn f)))
  let t1 ← IO.monoNanosNow
  match r with
  | .ok (lps, ty, pf) =>
    let nm := modePfx m ++ f
    let d : TheoremVal := { name := nm, levelParams := lps, type := ty, value := pf }
    let env0 ← getEnv
    let r2 ← observing (liftCoreM (addDecl (.thmDecl d)))
    let t2 ← IO.monoNanosNow
    match r2 with
    | .ok _ => return (none, (t1 - t0) / 1000000, (t2 - t1) / 1000000)
    | .error ex =>
      -- a failed `addDecl` must not leave the name for callers to use
      setEnv env0
      let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
      return (some s!"kernelfail\t{why}", (t1 - t0) / 1000000, (t2 - t1) / 1000000)
  | .error ex =>
    let why := (← ex.toMessageData.toString).take msgLen |>.replace "\n" " "
    return (some s!"fail\t{why}", (t1 - t0) / 1000000, 0)

/-- Prove `f` in mode `m`: `none` on success, else the failure. -/
meta def proveIn (f : Name) (m : Expr × Expr) : CommandElabM (Option String × Nat × Nat) := do
  preciseRef.set false
  -- the system-register dispatchers are one large case split each
  let hb := if let some k := (← hbOverride.get) then k * fnHeartbeats else if f.toString.startsWith "ArmFull.Functions.AArch64_SysReg" ||
      f.toString.startsWith "ArmFull.Functions.AArch64_AutoGen_SysReg"
    then 4 * fnHeartbeats else fnHeartbeats
  let r ← proveIn1 f m hb
  match r.1 with
  | some why =>
    if (why.splitOn "free variables").length > 1 then
      -- a cached proof leaked a branch hypothesis: scope the cache to each branch, then track
      -- the hypotheses each proof uses
      preciseRef.set true
      let r2 ← proveIn1 f m hb
      preciseRef.set false
      return r2
    return r
  | none => return r

/-- Prove each `f`, callee first: keep (`ZP EL0 EL0`) and anywhere (`ZP TT TT`); where keep
fails, no return (`ZP TT FF`) and exit (`ZP EL0 TT`). Report the functions keep fails for, with
the modes they were proved in: `name<TAB>reason<TAB>modes`. -/
meta def runDirect (fs : Array Name) (pos0 : Nat := 0) : CommandElabM Unit := do
  let mut proved : Nat := 0; let mut buildMs : Nat := 0; let mut kernelMs : Nat := 0
  let mut failed : Array String := #[]
  let mut counts : Array Nat := #[0, 0, 0, 0]
  ensureRef.set ensureLemma
  for (f, i) in fs.zipIdx do
    if inlineOK.contains f || (← getEnv).contains (modePfx (eE, eE) ++ f) ||
        (← getEnv).contains (modePfx (eT, eT) ++ f) then
      continue
    if f.isAnonymous then
      failed := failed.push s!"{pos0 + i}\tskipped"
      continue
    let monadic ← liftTermElabM do
      let ci ← getConstInfo f
      forallTelescope ci.type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    let s := f.getString!
    if s.startsWith "execute_aarch32" || s.startsWith "decode_aarch32" ||
        s.startsWith "__DecodeT32" || s.startsWith "__DecodeA32" ||
        s.startsWith "AArch32_AutoGen_" || s.startsWith "AArch32_SysReg" || s == "AArch32_TakeReset" || s == "AArch32_IMPDEFResets" || s == "AArch32_ResetControlRegisters" ||
        (s.splitOn "_SysRegRead32_").length > 1 || (s.splitOn "_SysRegWrite32_").length > 1 ||
        (s.splitOn "_SysRegRead64_").length > 1 || (s.splitOn "_SysRegWrite64_").length > 1 ||
        s.startsWith "AArch64_AutoGen_ArchitectureReset" || s == "__Reset" ||
        s == "AArch64_IMPDEFResets" || s == "ResetControlRegisters" ||
        s == "AArch64_ResetControlRegisters" || s == "AArch64_ResetSpecialRegisters" ||
        s == "AArch64_ResetSIMDFPRegisters" || s == "AArch64_ResetGeneralRegisters" ||
        s == "TakeReset" || s == "AArch64_TakeReset" then
      continue
    let (rK, b1, k1) ← proveIn f (eE, eE)
    buildMs := buildMs + b1; kernelMs := kernelMs + k1
    if rK.isNone then
      counts := counts.modify 0 (· + 1)
      proved := proved + 1
    else
      let why := rK.getD ""
      let (rU, b2, k2) ← proveIn f (eT, eT)
      buildMs := buildMs + b2; kernelMs := kernelMs + k2
      if rU.isNone then counts := counts.modify 2 (· + 1)
      let (rN, b3, k3) ← proveIn f (eT, eF)
      buildMs := buildMs + b3; kernelMs := kernelMs + k3
      let mut modes := (if rU.isNone then ["U"] else [])
      if rN.isNone then
        counts := counts.modify 3 (· + 1); modes := modes ++ ["N"]
      else
        modes := modes ++ [s!"N: {(rN.getD "").take 300}"]
        let (rX, b4, k4) ← proveIn f (eE, eT)
        buildMs := buildMs + b4; kernelMs := kernelMs + k4
        if rX.isNone then
          counts := counts.modify 1 (· + 1); modes := modes ++ ["X"]
      failed := failed.push s!"{f}\t{why}\t[{",".intercalate modes}]"
  let summary := s!"o_direct: keep {counts[0]!}, exit {counts[1]!}, anywhere {counts[2]!}, noret {counts[3]!} ({buildMs} ms build, {kernelMs} ms kernel)"
  if failed.isEmpty then
    logInfo m!"{summary}"
  else if ← softRef.get then
    logWarning m!"{summary}; keep fails for {failed.size}:\n{"\n".intercalate failed.toList}"
  else
    logError m!"{summary}; keep fails for {failed.size}:\n{"\n".intercalate failed.toList}"

/-- `RLDirect.f` for the functions at the given positions of the call order of `root`. -/
elab "#o_direct " root:ident " [" idx:num,* "]" : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  runDirect (idx.getElems.filterMap fun i => order[i.getNat]?)

/-- `RLDirect.f` for the positions `a ≤ i < b` of the call order of `root`. -/
elab "#o_direct_range " root:ident a:num b:num skip:num* : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let sk := skip.map (·.getNat)
  let fs := (order.extract a.getNat b.getNat).zipIdx.map fun (f, i) =>
    if sk.contains (a.getNat + i) then Name.anonymous else f
  runDirect fs a.getNat

/-- `mr_prove`: a `MemReify p` goal, by `buildMR`. -/
elab "mr_prove" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let p := ty.appArg!
  let α := (← whnfR (← inferType p)).appArg!
  let pf ← buildMR p α
  unless ← isDefEq (← inferType pf) ty do throwError "mr_prove: proof type mismatch"
  g.assign pf
  Lean.Elab.Tactic.replaceMainGoal []

/-- `z_prove`: close a goal `ZP A B p` with the generator. -/
elab "o_prove" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity RL 5 do throwError "o_prove: not a ZP goal: {ty}"
  buildCache.set {}
  let pf ← withConfig (fun c => { c with zetaDelta := false }) <|
    withMode (ty.getArg! 1, ty.getArg! 2) (build ty.appArg! (ty.getArg! 3))
  unless ← isDefEq (← inferType pf) ty do throwError "o_prove: proof type mismatch"
  g.assign pf
  Lean.Elab.Tactic.replaceMainGoal []


/-- `#o_explain f`: prove `f` and print the side conditions that failed, with their context. -/
elab "#o_explain " f:ident : command => do
  sideLog.set #[]
  let r ← liftTermElabM <| (fun x => tryCatchRuntimeEx (Except.ok <$> x)
      (fun ex => pure (Except.error ex))) <|
    withConfig (fun c => { c with zetaDelta := false }) (proveFn f.getId)
  let msg := match r with | .ok _ => "built" | .error _ => "error"
  logInfo m!"{msg}; {(← sideLog.get).size} failed side condition(s):\n{Format.joinSep (← sideLog.get).toList (Format.line ++ "----" ++ Format.line)}"

/-- `#o_direct_check root n`: every monadic function of the call order of `root` has its
`RLDirect` lemma, and there are `n` of them; an error otherwise. -/
elab "#o_direct_check " root:ident n:num : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let mut count : Nat := 0; let mut missing : Array Name := #[]
  for f in order do
    let monadic ← liftTermElabM do
      forallTelescope (← getConstInfo f).type fun _ rty => do
        try discard (toEStateM rty); pure true catch _ => pure false
    unless monadic do continue
    if inlineOK.contains f then continue
    count := count + 1
    unless (← getEnv).contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) do
      missing := missing.push f
  unless missing.isEmpty do
    throwError "o_direct_check: {missing.size} without a lemma: {missing.toList.take 10}"
  unless count == n.getNat do
    throwError "o_direct_check: {count} monadic functions, expected {n.getNat}"
  logInfo m!"o_direct_check: all {count} monadic functions of {root.getId} proved"

/-- `#o_hb k`: give every function `k` times the heartbeat budget. -/
elab "#o_hb " k:num : command => hbOverride.set (some k.getNat)

/-- `#o_direct_fn f`: prove the lemmas of `f` alone (its callees' lemmas must be in scope). -/
elab "#o_direct_fn " f:ident : command => runDirect #[f.getId] 0

/-- `#o_keep_fn f`: `f` in keep mode only, even when it has lemmas in other modes (a rule loaded
later, such as the `EDSCR` read-modify-write of `EdscrRMW.lean`, can make keep provable). -/
elab "#o_keep_fn " f:ident : command => do
  ensureRef.set ensureLemma
  if (← getEnv).contains (modePfx (eE, eE) ++ f.getId) then return
  -- precise mode: a branch-scoped cache, so no cached proof leaks a branch hypothesis
  preciseRef.set true
  let (r, b, k) ← proveIn1 f.getId (eE, eE) fnHeartbeats
  preciseRef.set false
  ensureRef.set (fun _ _ => pure false)
  match r with
  | none => logInfo m!"o_keep: {f.getId} ({b} ms build, {k} ms kernel)"
  | some why => logError m!"o_keep: {f.getId} fails: {why}"

/-- `#o_mode_fn f U` (or `N`, `X`), optionally `deep`: `f` in that mode only, whatever lemmas
it has in other modes; nothing if it has one in that mode. -/
elab "#o_mode_fn " f:ident md:ident deep:("deep")? : command => do
  ensureRef.set ensureLemma
  let m ← match md.getId.toString with
    | "U" => pure (eT, eT) | "N" => pure (eT, eF) | "X" => pure (eE, eT)
    | s => throwError "o_mode_fn: mode {s}: U, N or X"
  if (← getEnv).contains (modePfx m ++ f.getId) then return
  -- with `deep`, callees without a lemma in the mode they are called in are proved on demand
  ensureRef.set (if deep.isSome then ensureLemma else fun _ _ => pure false)
  preciseRef.set true
  let (r, b, k) ← proveIn1 f.getId m fnHeartbeats
  preciseRef.set false
  ensureRef.set (fun _ _ => pure false)
  match r with
  | none => logInfo m!"o_mode: {f.getId} {md.getId} ({b} ms build, {k} ms kernel)"
  | some why => logError m!"o_mode: {f.getId} {md.getId} fails: {why}"

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct
