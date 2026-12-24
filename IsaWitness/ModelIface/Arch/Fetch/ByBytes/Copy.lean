/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Side
public import IsaWitness.ModelIface.Arch.Fetch.ByBytes.KeepC
public meta import IsaWitness.ModelIface.Arch.Fetch.ByBytes.Path
public meta import Lean

/-!
# Fetch by bytes, 4: the copied fetch and its proof

`#side_by_side` makes, for every function `f` on the path, the copy `Copy.f bytes p` and proves
`Same.f : Rel m p (f ..) (Copy.f bytes p ..)` for bytes that agree with `m`. The copies are made
from the model's definitions whenever this module is built, and proved in the same build. The
command stops at the first function without a proof: if the model gets a form that has no rule here,
the build fails.

`#wrong_copies_fail` is a test in the same build: a copy with `true` changed to `false`, and a copy
that does not mark one of the writers, must both be refused.
-/

public section
open Lean Meta Elab Command Tactic
open IsaWitness.Std.Kit.Closure (St M)

namespace IsaWitness.Std.FetchByBytes
set_option autoImplicit false

/-- A join point: a fact about the two bindings, and the bodies for any two that satisfy it. -/
theorem jp2 {β : Sort _} {H B : β → β → Prop} (v w : β) (hv : H v w)
    (h : ∀ j k, H j k → B j k) : B v w := h v w hv

/-- The memory-read primitive, which the copy replaces by `readT`. -/
meta def readPrim : Name := ``ArmFull.ConcurrencyInterfaceV1.sail_mem_read

/-- `f` without its namespace. -/
meta def shortName (f : Name) : Name := f.replacePrefix `ArmFull.Functions .anonymous

/-- The name of the copy of `f`. -/
meta def copyName (f : Name) : Name := `IsaWitness.Std.FetchByBytes.Copy ++ shortName f

/-- The name of the theorem about the copy of `f`. -/
meta def sameName (f : Name) : Name := `IsaWitness.Std.FetchByBytes.Same ++ shortName f

/-- `Nat → Option (BitVec 8)` -/
meta def bytesTy : Expr :=
  mkForall `a .default (mkConst ``Nat)
    (mkApp (mkConst ``Option [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)))

/-- A wrong change to a copy, for the test: what to put for a constant. -/
abbrev Change := Name → Option Expr

/-- Add the copy of `f` under the name `new`. The memory read becomes `readT bytes`, a writer
becomes `mark p`, a function on the path its copy. `wrong` is only for the test. -/
meta def addCopy (f new : Name) (wrong : Change := fun _ => none) : MetaM Unit := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? f | throwError "no definition {f}"
  let val ← withLocalDeclD `bytes bytesTy fun b => withLocalDeclD `p (mkConst ``Mem) fun p => do
    let mut marks : NameMap Expr := {}
    for w in writers do
      let some c := env.find? w | throwError "no constant {w}"
      marks := marks.insert w (← forallTelescope c.type fun xs r => do
        mkLambdaFVars xs (mkApp2 (mkConst ``mark) p (← whnfR r).appArg!))
    let v := d.value.replace fun
      | .const c _ =>
        if let some e := wrong c then some e
        else if c == readPrim then some (mkApp (mkConst ``readT) b)
        else if let some e := marks.find? c then some e
        else if pathFns.contains c then some (mkApp2 (mkConst (copyName c)) b p)
        else none
      | _ => none
    mkLambdaFVars #[b, p] v
  check val
  let type := mkForall `bytes .default bytesTy (mkForall `p .default (mkConst ``Mem) d.type)
  addDecl (forceExpose := true) <| .defnDecl
    { name := new, levelParams := [], type, value := val, hints := .regular 1000, safety := .safe }

/-- `∀ m p bytes, (∀ a, bytes a = m.get? a) → ∀ xs, Rel m p (f xs) (new bytes p xs)` -/
meta def sameType (f new : Name) : MetaM Expr := do
  let some c := (← getEnv).find? f | throwError "no constant {f}"
  withLocalDecl `m .implicit (mkConst ``Mem) fun m =>
  withLocalDecl `p .implicit (mkConst ``Mem) fun p =>
  withLocalDecl `bytes .implicit bytesTy fun b => do
    let agree ← withLocalDeclD `a (mkConst ``Nat) fun a => do
      mkForallFVars #[a] (← mkEq (mkApp b a) (← mkAppM ``Std.ExtHashMap.get? #[m, a]))
    withLocalDeclD `h agree fun h => forallTelescope c.type fun xs _ => do
      let r ← mkAppM ``Rel
        #[m, p, mkAppN (mkConst f) xs, mkAppN (mkApp2 (mkConst new) b p) xs]
      mkForallFVars (#[m, p, b, h] ++ xs) r

/-- Without metadata and beta-redexes at the head. -/
meta partial def strip (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isMData then strip e else e

/-- Is `r` the type of a program, plain or with early return? With early return: `some true`. -/
meta def programKind (r : Expr) : MetaM (Option Bool) := do
  let r ← whnfR r
  if r.isAppOf ``ExceptT then return some true
  if r.isAppOf ``EStateM || r.isAppOf ``Sail.ConcurrencyInterfaceV1.PreSailM then
    return some false
  return none

/-- One goal `R x y`, taken apart: `R` is `Rel m p` or `RelE m p` with its type arguments. -/
structure Sides where
  /-- `Rel`, not `RelE` -/
  plain : Bool
  R : Expr
  x : Expr
  y : Expr

meta def Sides.goal (s : Sides) (x y : Expr) : Expr := mkApp2 s.R x y

/-- The relation for programs of the kind `early`, with the memories of `s`. -/
meta def Sides.rel (s : Sides) (early : Bool) (x y : Expr) : MetaM Expr :=
  mkAppM (if early then ``RelE else ``Rel) #[s.R.getArg! 0, s.R.getArg! 1, x, y]

/-- A `let` on both sides. A program that differs is proved once, as a join point. -/
meta def stepLet (g : MVarId) (s : Sides) (n : Name) (ty v b w c : Expr) :
    MetaM (List MVarId) := do
  let kind ← forallTelescope ty fun _ r => programKind r
  let some early := if v == w then none else kind
    | return [← g.replaceTargetDefEq (s.goal (b.instantiate1 v) (c.instantiate1 w))]
  let fact (v w : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
    mkForallFVars xs (← s.rel early (strip (mkAppN v xs)) (strip (mkAppN w xs)))
  let two (k : Expr → Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD n ty fun i => withLocalDeclD n ty fun j => k i j
  let g1 ← mkFreshExprSyntheticOpaqueMVar (← fact v w)
  let H ← two fun i j => do mkLambdaFVars #[i, j] (← fact i j)
  let B ← two fun i j =>
    mkLambdaFVars #[i, j] (s.goal (b.instantiate1 i) (c.instantiate1 j))
  let g2 ← mkFreshExprSyntheticOpaqueMVar (← two fun i j => do
    withLocalDeclD `h (← fact i j) fun h =>
      mkForallFVars #[i, j, h] (s.goal (b.instantiate1 i) (c.instantiate1 j)))
  g.assign (mkAppN (mkConst ``jp2 [← getLevel ty]) #[ty, H, B, v, w, g1, g2])
  let (_, a) ← g1.mvarId!.intros
  let (_, b) ← g2.mvarId!.introNP 3
  return [a, b]

/-- The same `match` with the same subjects on both sides: one goal for each alternative. -/
meta def stepMatch (g : MVarId) (s : Sides) (c : Name) (us : List Level) (mi : MatcherInfo) :
    MetaM (List MVarId) := do
  let xs := s.x.getAppArgs
  let ys := s.y.getAppArgs
  unless s.y.getAppFn.isConstOf c && xs.size == mi.arity && ys.size == mi.arity do
    throwError "the sides differ at {c}"
  let first := mi.getFirstDiscrPos
  let subjects := xs.extract first (first + mi.numDiscrs)
  unless subjects == ys.extract first (first + mi.numDiscrs) do
    throwError "different subjects of {c}"
  let put (zs is : Array Expr) : Expr :=
    mkAppN s.x.getAppFn (zs.extract 0 first ++ is ++ zs.extract (first + mi.numDiscrs) zs.size)
  let motive ← lambdaTelescope xs[mi.numParams]! fun is _ => do
    unless is.size == mi.numDiscrs do throwError "motive of {c}"
    mkLambdaFVars is (← s.rel (!s.plain) (put xs is) (put ys is))
  let us := match mi.uElimPos? with | some i => us.set i Level.zero | none => us
  let mut pf := mkAppN (mkConst c us) ((xs.extract 0 mi.numParams).push motive ++ subjects)
  let mut goals := #[]
  for _ in [0:mi.numAlts] do
    let .forallE _ alt _ _ ← whnf (← inferType pf) | throwError "alternatives of {c}"
    let a ← mkFreshExprSyntheticOpaqueMVar alt.headBeta
    pf := mkApp pf a
    let (_, a) ← a.mvarId!.introNP (← forallTelescope alt fun zs _ => pure zs.size)
    goals := goals.push (← a.withContext do
      let t := (← a.getType).headBeta
      let red (e : Expr) : MetaM Expr := do
        let .reduced e ← reduceMatcher? e | throwError "an alternative of {c} does not compute"
        return e
      a.replaceTargetDefEq
        (mkApp2 t.appFn!.appFn! (← red t.appFn!.appArg!) (← red t.appArg!)))
  g.assign pf
  return goals.toList

/-- The rule for the head `c` of the program. -/
meta def ruleFor (c : Name) (plain : Bool) : TacticM (TSyntax `tactic) :=
  match c, plain with
  | ``Bind.bind, true => `(tactic| refine Rel.bind ?_ (fun _ => ?_))
  | ``Bind.bind, false => `(tactic| refine RelE.bind ?_ (fun _ => ?_))
  | ``ite, true => `(tactic| refine Rel.ite _ ?_ ?_)
  | ``ite, false => `(tactic| refine RelE.ite _ ?_ ?_)
  | ``dite, true => `(tactic| refine Rel.dite _ (fun _ => ?_) (fun _ => ?_))
  | ``dite, false => `(tactic| refine RelE.dite _ (fun _ => ?_) (fun _ => ?_))
  | ``Functor.map, true => `(tactic| refine Rel.map _ ?_)
  | ``Functor.map, false => `(tactic| refine RelE.map _ ?_)
  | ``ArmFull.SailME.run, true => `(tactic| refine Rel.runME ?_)
  | ``ArmFull.sailUntilFuelM, true =>
    `(tactic| refine Rel.until _ _ (fun _ => ?_) (fun _ => ?_))
  | ``ArmFull.sailUntilFuelM, false =>
    `(tactic| refine RelE.until _ _ (fun _ => ?_) (fun _ => ?_))
  | ``ForIn.forIn, true =>
    `(tactic| first
      | refine Rel.forInt _ _ (fun _ _ => ?_)
      | refine Rel.forList _ _ (fun _ _ => ?_))
  | ``ForIn.forIn, false =>
    `(tactic| first
      | refine RelE.forInt _ _ (fun _ _ => ?_)
      | refine RelE.forList _ _ (fun _ _ => ?_))
  | c, plain =>
    if !plain && [``MonadLiftT.monadLift, ``MonadLift.monadLift, ``liftM,
        ``ExceptT.lift].contains c then
      `(tactic| refine RelE.lift ?_)
    else throwError "side by side: no rule for {c}"

/-- One step for one goal. -/
meta def step (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t := strip (← instantiateMVars (← g.getType))
  let plain := t.isAppOfArity ``Rel 5
  unless plain || t.isAppOfArity ``RelE 6 do throwError "not a side-by-side goal: {t}"
  let s : Sides :=
    { plain, R := t.appFn!.appFn!, x := strip t.appFn!.appArg!, y := strip t.appArg! }
  let g ← g.replaceTargetDefEq (s.goal s.x s.y)
  let run (tac : TSyntax `tactic) : TacticM (List MVarId) := Tactic.run g (evalTactic tac)
  if s.x == s.y then
    if plain then return ← run (← `(tactic| (refine Rel.leaf ?_; mem_free; done)))
    return ← run (← `(tactic| (unfold RelE; refine Rel.leaf ?_; mem_free; done)))
  if let .letE n ty v b _ := s.x then
    if let .letE _ _ w c _ := s.y then return ← stepLet g s n ty v b w c
  let f := s.x.getAppFn
  if f.isFVar then
    for l in ← getLCtx do
      if l.isImplementationDetail then continue
      let fits ← forallTelescope l.type fun _ r =>
        pure ((r.isAppOf ``Rel || r.isAppOf ``RelE) && r.appFn!.appArg!.getAppFn == f)
      if fits then return ← g.apply l.toExpr
    throwError "side by side: no fact about {f}"
  let .const c us := f | throwError "side by side: stuck at {s.x}"
  if writers.contains c then return ← run (← `(tactic| exact Rel.mark _))
  if c == readPrim then return ← run (← `(tactic| exact readR (by assumption) _))
  if pathFns.contains c then
    return ← run (← `(tactic| exact $(mkCIdent (sameName c)) (by assumption) ..))
  if let some mi ← getMatcherInfo? c then return ← stepMatch g s c us mi
  run (← ruleFor c plain)

/-- All steps. -/
elab "side_by_side" : tactic => do
  let mut goals := [← getMainGoal]
  repeat
    match goals with
    | [] => break
    | g :: rest => goals := (← step g) ++ rest
  replaceMainGoal []

/-- Prove that `new` is a copy of `f`, and add the theorem `thm`. Any failure is an error. -/
meta def addSame (f new thm : Name) : TermElabM Unit := Term.withoutErrToSorry do
  let type ← sameType f new
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let F := mkCIdent f
  let N := mkCIdent new
  let left ← Tactic.run goal.mvarId! <| Tactic.withoutRecover do
    evalTactic (← `(tactic| (intros; delta $F:ident $N:ident; side_by_side)))
  unless left.isEmpty do throwError "{f}: {left.length} goals left"
  let value ← instantiateMVars goal
  if value.hasExprMVar || value.hasSorry then throwError "{f}: the proof is not complete"
  addDecl (.thmDecl { name := thm, levelParams := [], type, value })

/-- The copy of each function on the path, and its theorem. -/
elab "#side_by_side" : command => do
  for f in pathFns do
    liftTermElabM do
      addCopy f (copyName f)
      addSame f (copyName f) (sameName f)
  logInfo m!"side by side: {pathFns.length} functions copied and proved: {pathFns}"

/-- Test: the copy of `f` with the change `wrong` must have no proof. Nothing is kept. -/
meta def mustFail (what : String) (f : Name) (wrong : Change) : CommandElabM Unit := do
  let some (.defnInfo d) := (← getEnv).find? f | throwError "no definition {f}"
  unless (d.value.find? fun | .const c _ => (wrong c).isSome | _ => false).isSome do
    throwError "test '{what}': nothing to change in {f}"
  let env ← getEnv
  let messages := (← get).messages
  let refusal? ← liftTermElabM do
    addCopy f (copyName f ++ `wrong) wrong
    try
      addSame f (copyName f ++ `wrong) (sameName f ++ `wrong)
      return none
    catch e => return some (← e.toMessageData.toString)
  modify fun s => { s with messages }
  setEnv env
  let some refusal := refusal?
    | throwError "test '{what}': the wrong copy of {f} was accepted"
  logInfo m!"test '{what}': the wrong copy of {f} is refused: {refusal.take 200}"

/-- Two wrong copies that must be refused. -/
elab "#wrong_copies_fail" : command => do
  mustFail "true changed to false" ``ArmFull.Functions.FetchDescriptor fun c =>
    if c == ``Bool.true then some (mkConst ``Bool.false) else none
  mustFail "a writer without mark" ``ArmFull.Functions.AArch64_S1Walk fun c =>
    if c == ``ArmFull.Functions.AArch64_MemSwapTableDesc then some (mkConst c) else none

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

#side_by_side
#wrong_copies_fail

end IsaWitness.Std.FetchByBytes
end
