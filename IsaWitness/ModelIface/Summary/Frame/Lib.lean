module
public import IsaWitness.ModelIface.Summary.Frame.Rules
public import IsaWitness.ModelIface.Summary.Frame.Sig
public import IsaWitness.ModelIface.Summary.Frame.Kit
public meta import Lean
public section
/-!
# ModelIface G: the frame engine (private)

`#g_ok f [c, ...] #[i, ...]` proves `ok.f : ∀ (L : FLaws), (callee guarantees) → ∀ xs, Respects
sig.f (f xs)`
by replaying the literal rule-index script `#[i, ...]` over the flattened rule table `Summary.alts`:
one
recorded
alternative per goal, depth-first, never a search. The callees `c` are assumed (assume-guarantee);
`#g_link`
composes the per-function lemmas into `okL.f : ∀ L, ∀ xs, Respects sig.f (f xs)`.

`#g_rec` is the recorder: it runs the search and writes the scripts as `#g_ok` lines. It is used by
the
generator's record step only, never by a committed module.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option Elab.async false
namespace IsaWitness.ModelIface.Summary
set_option autoImplicit false
open IsaWitness.Std IsaWitness.ModelIface
open Lean Meta Elab Term Command Tactic

/-- The laws hypothesis `L : FLaws` of the current goal. -/
elab "g_L%" : term => do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isConstOf ``FLaws then return d.toExpr
  throwError "g_L%: no FLaws hypothesis in context"

meta def lawsHyp : MetaM Expr := do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isConstOf ``FLaws then return d.toExpr
  throwError "no FLaws hypothesis in context"

meta def okName (f : Name) : Name := `IsaWitness.ModelIface.Summary.ok ++ f
meta def linkName (f : Name) : Name := `IsaWitness.ModelIface.Summary.okL ++ f
meta def regSetName (r : Name) : Name := `IsaWitness.ModelIface.Summary.reg.setCopy ++ r
meta def regElName (r : Name) : Name := `IsaWitness.ModelIface.Summary.reg.keepsEL ++ r

/-- `∀ xs, Respects σ (f xs)` over all of `f`'s binders. -/
meta def stmtOf (f σ : Expr) : MetaM Expr := do
  forallTelescope (← inferType f) fun xs _ => do
    mkForallFVars xs (← mkAppM ``Respects #[σ, mkAppN f xs])

/-- The goal's summary and program, for a goal `@Respects α σ p`. -/
meta def respectsParts (t : Expr) : MetaM (Expr × Expr × Expr) := do
  unless t.isAppOfArity ``Respects 3 do throwError "not a Respects goal"
  return (t.getArg! 0, t.getArg! 1, t.getArg! 2)

/-- The `wf` lemma of a generated summary constant. -/
meta def wfOf (σ : Expr) : MetaM Expr := do
  let some c := σ.constName? | throwError "summary is not a generated constant"
  let some f := (c.replacePrefix `IsaWitness.ModelIface.Summary.sig .anonymous) |> some
    | throwError "wf"
  return Lean.mkConst (wfName f)

/-- `pure a` at the goal's own type arguments. -/
elab "g_pure" : tactic => withMainContext do
  let g ← getMainGoal
  let (α, τ, p) ← respectsParts (← instantiateMVars (← g.getType))
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  g.assign (mkAppN (Lean.mkConst ``pureG) #[← lawsHyp, τ, α, p.getArg! 3])
  replaceMainGoal []

/-- A call `c xs` of an assumed callee: `callR` with the callee's hypothesis, both `wf` lemmas and
one
kernel `decide` of `LeB`. -/
elab "g_known" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (α, τ, p) ← respectsParts t
  let some n := p.getAppFn.constName? | throwError "no head"
  let sigN := sigName n
  let mut hyp? : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isForall && ty.getUsedConstants.contains sigN && ty.getUsedConstants.contains n then
      hyp? := some d.toExpr; break
  let some h := hyp? | throwError "no hypothesis for callee {n}"
  let σ := Lean.mkConst sigN
  let leb ← mkEq (mkApp2 (Lean.mkConst ``FnSummary.LeB) σ τ) (Lean.mkConst ``Bool.true)
  let call := mkAppN (Lean.mkConst ``callR)
    #[← lawsHyp, τ, σ, α, p, Lean.mkConst (wfName n), ← wfOf τ, mkAppN h p.getAppArgs, ←
        mkDecideProof leb]
  g.assign call
  replaceMainGoal []

/-- The `RegSetCopy` fact of register reference `r` with locations `ls`: the G-data lemma when `r`
is a
closed constant that has one, else proved here (`rfl`, or a whole-register copy equation). -/
meta def regSetCopy (r : Expr) (ls : Expr) : TacticM Expr := do
  if !r.hasFVar && !r.hasMVar then
    if let some rn := r.getAppFn.constName? then
      if r.getAppNumArgs == 1 || r.getAppNumArgs == 0 then
        let nm := regSetName rn
        if (← getEnv).contains nm then return mkAppN (Lean.mkConst nm) r.getAppArgs
  let ty ← mkAppM ``RegSetCopy #[r, ls]
  let m ← mkFreshExprMVar ty
  -- pick the copy lemma by the register's head constant: elaborating a non-matching lemma first
  -- costs a failed coercion search (about 0.6 s each, e.g. `Vector (BitVec 64) 32` to `BitVec 64`)
  let tac ← match r.getAppFn.constName? with
    | some ``ArmFull.Regs.ref_gpr => `(tactic| (intro v rs; exact gpr_copy_set _ _ v rs))
    | some ``ArmFull.Register.PSTATE => `(tactic| (intro v rs; exact pstate_copy_set v rs))
    | some ``ArmFull.Register._P => `(tactic| (intro v rs; exact p_copy_set v rs))
    | some ``ArmFull.Register._Z => `(tactic| (intro v rs; exact z_copy_set v rs))
    | _ => `(tactic| first
      | (intro _ _; rfl)
      | (intro v rs; exact gpr_copy_set _ _ v rs)
      | (intro v rs; exact pstate_copy_set v rs)
      | (intro v rs; exact p_copy_set v rs)
      | (intro v rs; exact z_copy_set v rs))
  -- `Tactic.run` turns recovery back on: a failing nested `by` would become `sorryAx` silently
  let [] ← Lean.Elab.Tactic.run m.mvarId! (withoutRecover (evalTactic tac))
    | throwError "RegSetCopy left goals"
  instantiateMVars m

/-- A register write `writeReg r x`: `writeRegR` with `r`'s canonical locations, its `RegSetCopy`,
one
mask `decide`, and the EL side (`RegKeepsEL` by `rfl`, or vacuous when `τ` may change EL). -/
elab "g_wr" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, τ, p) ← respectsParts (← instantiateMVars (← g.getType))
  let some h := p.getAppFn.constName? | throwError "no head"
  unless writeHeads.contains h do throwError "not a register write"
  let args := p.getAppArgs
  let r := args[args.size - 2]!
  let x := args[args.size - 1]!
  let ls ← mkListLit (Lean.mkConst ``Loc) (← regLocs r).toList
  let α ← inferType x
  let hset ← regSetCopy r ls
  let hm ← mkDecideProof (← mkEq (← mkAppM ``HAnd.hAnd #[← mkAppM ``maskOf #[ls],
    mkApp (Lean.mkConst ``FnSummary.wmask) τ]) (← mkAppM ``maskOf #[ls]))
  let elTy ← mkArrow (← mkEq (mkApp (Lean.mkConst ``FnSummary.elChange) τ) (
      Lean.mkConst ``Bool.false))
    (← mkAppM ``RegKeepsEL #[r])
  let hel ← mkFreshExprMVar elTy
  let tEl ← `(tactic| first | (intro h; exact absurd h (by decide)) | (intro _ _ _; rfl))
  let [] ← Lean.Elab.Tactic.run hel.mvarId! (withoutRecover (evalTactic tEl))
    | throwError "g_wr: EL side left goals"
  let pf := mkAppN (Lean.mkConst ``writeRegR) #[← lawsHyp, τ, α, r, x, ls, ← wfOf τ, hset, hm, hel]
  unless ← isDefEq (← inferType pf) (← g.getType) do throwError "g_wr: type mismatch"
  g.assign pf
  replaceMainGoal []

/-- `throw e`: a listed architectural kind, or a model error under `mayFail`. -/
macro "g_throw" : tactic => `(tactic| first
  | exact throwUserG g_L% _ (by assumption)
  | exact throwUserG g_L% _ (by decide)
  | exact throwFailG g_L% _ (fun _ h => by cases h) (by decide)
  | exact throwAdmG g_L% _ (by assumption))

macro "g_armthrow" : tactic => `(tactic| first
  | exact armThrowG g_L% _ (by assumption)
  | exact armThrowG g_L% _ (by decide)
  | exact armThrowG g_L% _ (by simp only [RaiseKind.of]; decide))

macro "g_forinE" : tactic => `(tactic| first
  | refine forInIntE g_L% _ _ _ (fun _ _ => ?_)
  | refine forInListE g_L% _ _ _ (fun _ _ => ?_))

macro "g_forinG" : tactic => `(tactic| first
  | refine forInIntG g_L% _ _ _ (fun _ _ => ?_)
  | refine forInListG g_L% _ _ _ (fun _ _ => ?_))

/-- Unfold the function `f` at the head of an `ok.f` goal. -/
macro "g_unfold " f:ident : tactic => `(tactic| first
  | (delta $f:ident; ev_head WellFounded.Nat.fix)
  | (delta $f:ident; ev_head_unary)
  | unfold $f:ident)

/-- `ev_hyp`, trying first the hypotheses whose type mentions the join point (the only ones that
can close the goal without unfolding: the join point is an abstract local), then all of them as
before. -/
elab "ev_hyp2" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  unless f.isFVar do throwError "head is not local"
  let ds := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d
  let (pre, post) := ds.partition fun d => d.fvarId != f.fvarId! && d.type.containsFVar f.fvarId!
  for d in pre ++ post do
    let pf := mkAppN d.toExpr p.getAppArgs
    let ok ← try
        let ty ← inferType pf
        isDefEq ty t
      catch _ => pure false
    if ok then
      g.assign pf
      replaceMainGoal []
      return
  throwError "no hypothesis for the local call"

/-- The flattened rule table: the alternatives of the v9 `sum_free` loop, in order, each one
recorded index. -/
meta def alts : TacticM (Array Syntax) := do
  return #[
    ← `(tactic| (ev_beta)),
    ← `(tactic| (g_pure)),
    ← `(tactic| (ev_jp)),
    ← `(tactic| (ev_hyp2)),
    ← `(tactic| (g_known)),
    ← `(tactic| (g_wr)),
    ← `(tactic| ((ev_head Bind.bind; refine bindG g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head ite; refine iteG g_L% _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
                          refine sailTryCatchG g_L% _ _ ?_ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head ArmFull.sailTryCatch; refine armTryCatchG g_L% _ _ ?_ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head WellFounded.Nat.fix; refine natFixG g_L% _ _ (fun _ _ _ => ?_) _))),
    ← `(tactic| ((ev_head dite; refine diteG g_L% _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head Functor.map; refine mapG g_L% _ _ ?_))),
    ← `(tactic| ((ev_head Pure.pure; exact pureG g_L% _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact readRegG g_L% _))),
    ← `(tactic| ((ev_head EStateM.throw; g_throw))),
    ← `(tactic| ((ev_head MonadExcept.throw; g_throw))),
    ← `(tactic| ((ev_head MonadExceptOf.throw; g_throw))),
    ← `(tactic| ((ev_head ArmFull.sailThrow; g_armthrow))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailThrow;
                          unfold Sail.ConcurrencyInterfaceV1.PreSail.sailThrow; g_throw))),
    ← `(tactic| ((ev_head EStateM.tryCatch; refine tryCatchG g_L% _ _ ?_ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact logEventG g_L% _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact occLabelG g_L% _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact chooseAtG g_L% _ _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose;
                          exact chooseG g_L% _ (by decide)))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read;
                          exact memReadG g_L% _ (by decide)))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
                          refine runME g_L% _ ?_ (fun k => by cases k <;> decide) (by decide)))),
    ← `(tactic| ((ev_head Eq.ndrec_symm; refine ndrecG g_L% _ _ ?_))),
    ← `(tactic| ((ev_head run Bind.bind; refine bindE g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ite; refine iteE g_L% _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head run dite; refine diteE g_L% _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head run Pure.pure; exact pureE g_L% _))),
    ← `(tactic| ((ev_head run MonadExcept.throw; exact throwE g_L% _))),
    ← `(tactic| ((ev_head run MonadExceptOf.throw; exact throwE g_L% _))),
    ← `(tactic| ((ev_head run ExceptT.lift; refine liftE g_L% _ ?_))),
    ← `(tactic| ((ev_head run MonadLiftT.monadLift; refine monadLiftE g_L% _ ?_))),
    ← `(tactic| ((ev_head run MonadLift.monadLift; refine monadLiftE g_L% _ ?_))),
    ← `(tactic| ((ev_head run liftM; refine monadLiftE g_L% _ ?_))),
    ← `(tactic| ((ev_head run Functor.map; refine mapE g_L% _ _ ?_))),
    ← `(tactic| ((ev_head run Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE;
                          refine sailTryCatchE g_L% _ _ ?_ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailTryCatchE;
                          refine sailTryCatchE g_L% _ _ ?_ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailUntilFuelM;
                          refine untilE g_L% _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide)))),
    ← `(tactic| ((ev_head run ArmFull.sailWhileFuelM;
                          refine whileE g_L% _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide)))),
    ← `(tactic| ((ev_head ArmFull.sailUntilFuelM;
                          refine untilG g_L% _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide)))),
    ← `(tactic| ((ev_head ArmFull.sailWhileFuelM;
                          refine whileG g_L% _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide)))),
    ← `(tactic| ((ev_head run ForIn.forIn; g_forinE))),
    ← `(tactic| ((ev_head ForIn.forIn; g_forinG))),
    ← `(tactic| ((ev_casesOn))),
    ← `(tactic| ((ev_cases))),
    ← `(tactic| ((ev_head ArmFull.SailME.run;
                          refine runSME g_L% _ ?_ (fun k => by cases k <;> decide) (by decide)))),
    ← `(tactic| ((ev_head run ArmFull.SailME.throw; exact throwSME g_L% _))),
    ← `(tactic| (ev_asrun)),
    ← `(tactic| (exact readRegG g_L% _)),
    ← `(tactic| (exact logEventG g_L% _)),
    ← `(tactic| (exact occLabelG g_L% _)),
    ← `(tactic| (exact chooseAtG g_L% _ _)),
    ← `(tactic| (exact chooseG g_L% _ (by decide))),
    ← `(tactic| (exact pureG g_L% _)),
    ← `(tactic| (exact throwUserG g_L% _ (by assumption))),
    ← `(tactic| (exact throwUserG g_L% _ (by decide))),
    ← `(tactic| (exact throwFailG g_L% _ (fun _ h => by cases h) (by decide))),
    ← `(tactic| (exact assertG g_L% _ _ (by decide))),
    ← `(tactic| (exact pickG g_L% _ _ (by decide))),
    ← `(tactic| (exact rangeG g_L% _ _ _ (by decide))),
    ← `(tactic| (exact realG g_L% _)),
    ← `(tactic| (exact sqrtG g_L% _ (by decide))),
    ← `(tactic| (exact memReadG g_L% _ (by decide))),
    ← `(tactic| (exact memWriteG g_L% _ (by decide))),
    ← `(tactic| (exact writeBytesG g_L% _ _ _ (by decide))),
    ← `(tactic| (exact writeByteG g_L% _ _ (by decide))),
    ← `(tactic| ((ev_unfold_head))),
    ← `(tactic| ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])))]

/-- A replay fast path for one alternative of a rule table: the alternative at `idx`, when it is
`ev_head [run] head; refine rule _ .. ?_ (fun _ => ?_) ..`, builds the same application directly. -/
structure FastRule where
  /-- The alternative's index in the table. -/
  idx : Nat
  /-- The `ev_head` test: under `ExceptT.run` or not, and the program's head constant. -/
  isRun : Bool
  head : Name
  /-- The rule lemma applied to its fixed leading arguments (`g_L%` and the like). -/
  rule : MetaM Expr
  /-- The `?_` goals as (binder position counted from the end, binders each one introduces). -/
  goals : List (Nat × Nat)

/-- Runs `r` on `g`: the rule's remaining binders as fresh metavariables, solved by unifying its
conclusion with the goal (as `refine` does, without elaborating syntax). Returns the goals in the
order `refine` creates them, or `none` when the goal's shape differs (the caller then runs the
tactic). -/
meta def FastRule.run (r : FastRule) (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some p0 := t.getAppArgs.back? | return none
  let isRun := p0.getAppFn.constName? == some ``ExceptT.run
  unless isRun == r.isRun do return none
  let p := if isRun then p0.getAppArgs.back!.consumeMData else p0
  unless p.getAppFn.constName? == some r.head do return none
  let h ← r.rule
  let (xs, _, concl) ← forallMetaTelescope (← inferType h)
  unless ← isDefEq concl t do return none
  let mut out := []
  for (i, n) in r.goals do
    let x := xs[xs.size - 1 - i]!
    let ty ← instantiateMVars (← inferType x)
    let ty ← if n == 0 then pure ty else
      forallBoundedTelescope ty (some n) fun ys b => do mkForallFVars ys b.headBeta
    let gx ← mkFreshExprSyntheticOpaqueMVar ty
    x.mvarId!.assign gx
    let (_, g') ← gx.mvarId!.introN n
    out := out ++ [g']
  g.assign (← instantiateMVars (mkAppN h xs))
  return some out

/-- The two-goal bind shape `refine rule .. ?_ (fun _ => ?_)`. -/
meta def FastRule.bind (idx : Nat) (isRun : Bool) (rule : MetaM Expr) : FastRule :=
  { idx, isRun, head := ``Bind.bind, rule, goals := [(1, 0), (0, 1)] }

/-- The frame table's fast paths: `bindG` and `bindE`. -/
meta def frameFast : Array FastRule :=
  #[.bind 6 false (return mkApp (mkConst ``bindG) (← lawsHyp)),
    .bind 28 true (return mkApp (mkConst ``bindE) (← lawsHyp))]

/-- Depth-first walk, the shape of `repeat'`. Record (`replay := none`): the first succeeding
alternative per
goal is appended to `rec`. Replay: the next recorded index is applied, never a search. -/
meta partial def walk (as : Array Syntax) (g : MVarId) (rec : IO.Ref (Array Nat))
    (replay : Option (IO.Ref (List Nat))) (fast : Array FastRule := #[]) :
    TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  match replay with
  | some r =>
    let k :: rest := (← r.get) | throwError "g_replay: script exhausted"
    r.set rest
    let fastGs ← match fast.find? (·.idx == k) with
      | some fr => fr.run g
      | none => pure none
    let gs ← match fastGs with
      | some gs => pure gs
      | none => do setGoals [g]; withoutRecover (evalTactic as[k]!); getUnsolvedGoals
    let mut out := []
    for g' in gs do out := out ++ (← walk as g' rec replay fast)
    return out
  | none =>
    for i in [0:as.size] do
      let s ← saveState
      setGoals [g]
      try
        withoutRecover (evalTactic as[i]!)
        let gs ← getUnsolvedGoals
        rec.modify (·.push i)
        let mut out := []
        for g' in gs do out := out ++ (← walk as g' rec replay)
        return out
      catch _ => s.restore
    throwError "g_rec: no rule applies"

/-- `g_sig% f`: the summary literal of `f`, computed from its body and its callees' generated
summaries. -/
elab "g_sig% " f:ident : term => do
  let n := f.getId
  let some (.defnInfo d) := (← getEnv).find? n | throwError "g_sig%: {n} is not a definition"
  let t0 ← IO.monoMsNow
  let e ← (← summarize n d.value).toExpr
  if (← IO.getEnv "G_SIG_TIME").isSome then IO.eprintln s!"sigtime {n} {(← IO.monoMsNow) - t0}"
  return e

/-- `g_resp% f`: `∀ xs, Respects sig.f (f xs)`. -/
elab "g_resp% " f:ident : term => do
  let n := f.getId
  stmtOf (← mkConstWithLevelParams n) (Lean.mkConst (sigName n))

/-- `g_respF% f`: `g_resp%` of the model function `ArmFull.Functions.f`, named without resolution
(generated modules use short names, so lines fit C6 and no name resolves to the theorem itself). -/
elab "g_respF% " f:ident : term => do
  let n := `ArmFull.Functions ++ f.getId
  stmtOf (← mkConstWithLevelParams n) (Lean.mkConst (sigName n))

/-- `g_unfoldF f`: `g_unfold` of `ArmFull.Functions.f`, named without resolution. -/
elab "g_unfoldF " f:ident : tactic => do
  let fI : TSyntax `ident := mkCIdent (`ArmFull.Functions ++ f.getId)
  evalTactic (← `(tactic| g_unfold $fI))

/-- Replay a literal rule-index script over the table, depth-first; never a search. -/
elab "g_replay " "#[" ks:num,* "]" : tactic => do
  let r ← IO.mkRef (ks.getElems.toList.map (·.getNat))
  let rec ← IO.mkRef (#[] : Array Nat)
  let gs ← walk (← alts) (← getMainGoal) rec (some r) frameFast
  unless (← r.get).isEmpty do throwError "g_replay: script longer than the proof"
  setGoals gs

/-- The monadic model functions `n` calls, through non-monadic `ArmFull.Functions` helpers. -/
meta def monadicCallees (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some ci := env.find? n | return #[]
  let mut acc : NameSet := {}
  let mut seen : NameSet := {}
  let mut st : Array Name := ci.value!.getUsedConstants
  while h : st.size > 0 do
    let c := st.back
    st := st.pop
    if seen.contains c || c == n then continue
    seen := seen.insert c
    unless (`ArmFull.Functions).isPrefixOf c do continue
    if ← isMonadicFn c then acc := acc.insert c
    else if let some ci' := env.find? c then
      if let some v := ci'.value? then st := st ++ v.getUsedConstants
  return acc.toArray

/-- The callees a lemma cites, looking through register-reference setters (inlined at their calls).
-/
meta partial def cited (n : Name) : MetaM (Array Name) := do
  let mut out : Array Name := #[]
  for c in ← monadicCallees n do
    if ← takesRegRef c then
      for c' in ← cited c do
        unless out.contains c' || c' == n do out := out.push c'
    else unless out.contains c do out := out.push c
  return out

/-- Callee-first closure order of `n`: the monadic model functions `ok` lemmas are generated for
(register-reference setters excluded: they are inlined at their calls). -/
meta partial def order (n : Name) (seen : NameSet) (acc : Array Name) : MetaM (
    NameSet × Array Name) := do
  if seen.contains n then return (seen, acc)
  let mut seen := seen.insert n
  let mut acc := acc
  for c in ← cited n do
    (seen, acc) ← order c seen acc
  if (← isMonadicFn n) && !(← takesRegRef n) then acc := acc.push n
  return (seen, acc)

/-- Recorder helper: write the callee-first closure of the roots listed in `$G_ROOTS` (one per line)
to
`$G_ORDER_OUT`. -/
elab "#g_order" : command => do
  let some inp ← IO.getEnv "G_ROOTS" | throwError "g_order: G_ROOTS unset"
  let some out ← IO.getEnv "G_ORDER_OUT" | throwError "g_order: G_ORDER_OUT unset"
  let roots := (← IO.FS.lines inp).filter (· ≠ "")
  let mut seen : NameSet := {}
  let mut acc : Array Name := #[]
  for r in roots do
    (seen, acc) ← liftTermElabM (order r.toName seen acc)
  IO.FS.writeFile out ("\n".intercalate (acc.toList.map toString) ++ "\n")
  logInfo m!"g_order: {acc.size} functions"

/-- The statement of `ok.f`: `∀ L, (∀ ys, Respects sig.c (c ys)) → … → ∀ xs, Respects sig.f (f xs)`.
-/
meta def okType (f : Name) (cs : Array Name) : MetaM Expr := do
  let body ← stmtOf (← mkConstWithLevelParams f) (Lean.mkConst (sigName f))
  let hs ← cs.mapM fun c => do stmtOf (← mkConstWithLevelParams c) (Lean.mkConst (sigName c))
  withLocalDeclD `L (Lean.mkConst ``FLaws) fun L => do
    let t := hs.foldr (fun h acc => Lean.mkForall `hc .default h acc) body
    mkForallFVars #[L] t

/-- Elaborate `ok.f`: intros, unfold `f`, then `body` (replay or record) must close every goal. -/
meta def proveOk (f : Name) (cs : Array Name) (body : TacticM Unit) : TermElabM Unit := do
  let ty ← okType f cs
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let fI : TSyntax `ident := mkCIdent f
  let pre ← `(tactic| (intros; g_unfold $fI))
  let gs ← Tactic.run m.mvarId! (withoutRecover do evalTactic pre; body)
  unless gs.isEmpty do throwError "ok.{f}: {gs.length} goal(s) left"
  let pf ← instantiateMVars m
  if pf.hasMVar then throwError "ok.{f}: proof has metavariables"
  if pf.hasSorry then throwError "ok.{f}: proof uses sorry"
  addDecl <| Declaration.thmDecl { name := okName f, levelParams := [], type := ty, value := pf }

meta def withGenOptions {α : Type} (x : CommandElabM α) : CommandElabM α :=
  withScope (fun sc => { sc with opts := maxHeartbeats.set (
      maxRecDepth.set sc.opts 100000) 4000000 }) x

/-- `#g_ok f [c, ...] #[i, ...]`: `ok.f`, assuming the listed callees, by replaying the literal
script. -/
elab "#g_ok " f:ident " [" cs:ident,* "] " "#[" ks:num,* "]" : command => withGenOptions do
  let script := ks.getElems.toList.map (·.getNat)
  liftTermElabM <| proveOk f.getId (cs.getElems.map (·.getId)) do
    let r ← IO.mkRef script
    let rec ← IO.mkRef (#[] : Array Nat)
    let gs ← walk (← alts) (← getMainGoal) rec (some r)
    unless (← r.get).isEmpty do throwError "script longer than the proof"
    setGoals gs

/-- `#g_link f [c, ...]`: `okL.f : ∀ L, ∀ xs, Respects sig.f (f xs)` from `ok.f` and the callees'
`okL`. -/
elab "#g_link " f:ident " [" cs:ident,* "]" : command => liftTermElabM do
  let n := f.getId
  let csN := cs.getElems.map (·.getId)
  let ty ← withLocalDeclD `L (Lean.mkConst ``FLaws) fun L => do
    mkForallFVars #[L] (← stmtOf (← mkConstWithLevelParams n) (Lean.mkConst (sigName n)))
  let pf ← withLocalDeclD `L (Lean.mkConst ``FLaws) fun L => do
    let args := csN.map fun c => mkApp (Lean.mkConst (linkName c)) L
    mkLambdaFVars #[L] (mkAppN (Lean.mkConst (okName n)) (#[L] ++ args))
  addDecl <| Declaration.thmDecl { name := linkName n, levelParams := [], type := ty, value := pf }

/-- Recorder (generator record step only): for each listed function, in order, record its script and
append
`#g_ok f [callees] #[script]` to the file `$G_REC_OUT`. A function the search cannot close is
written as a
`-- FAIL` line. -/
elab "#g_rec" : command => withGenOptions do
  let some out ← IO.getEnv "G_REC_OUT" | throwError "g_rec: G_REC_OUT unset"
  let some inp ← IO.getEnv "G_REC_IN" | throwError "g_rec: G_REC_IN unset"
  -- no new function after the budget, so a batch ends under the per-process CPU cap
  let budget := ((← IO.getEnv "G_REC_BUDGET_MS").bind String.toNat?).getD 10000
  let start ← IO.monoMsNow
  for f in (← IO.FS.lines inp).filter (· ≠ "") do
    if (← IO.monoMsNow) - start > budget then break
    let n := f.toName
    let cs ← liftTermElabM (cited n)
    let rec ← IO.mkRef (#[] : Array Nat)
    let t0 ← IO.monoMsNow
    let ok ← try
        liftTermElabM <| proveOk n cs do
          let gs ← walk (← alts) (← getMainGoal) rec none
          setGoals gs
        pure true
      catch e =>
        logWarning m!"g_rec: {n}: {e.toMessageData}"
        pure false
    let h ← IO.FS.Handle.mk out .append
    let csT := ",".intercalate (cs.toList.map toString)
    let ksT := ",".intercalate ((← rec.get).toList.map toString)
    h.putStrLn s!"{n}\t{if ok then "ok" else "FAIL"}\t{csT}\t{ksT}\t{(← IO.monoMsNow) - t0}"

end IsaWitness.ModelIface.Summary
