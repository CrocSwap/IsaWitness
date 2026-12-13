module
public import IsaWitness.ModelIface.Summary.Rel.Regs
public import IsaWitness.ModelIface.Summary.Frame.Lib
public meta import Lean
public section
/-!
# ModelIface Summary: the relational engine (private)

For each function `f` of the union of the relational scopes, the generator emits

    theorem rel.f (L : FLaws) (h : g_rrel% c) … : g_rrel% f := by
      intros; g_unfold _root_.f; g_rreplay #[…]

which proves `∀ xs, RespectsRel sig.f (f xs)` by replaying a literal rule-index script over the
flattened table `relAlts`, with the callees assumed (assume-guarantee). Scopes enter only through
the Agreement bridge (`Summary.Rel.Rows.<Scope>`). The walk, the program-step tactics and the
summaries are the frame engine's.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option Elab.async false
namespace IsaWitness.ModelIface.Summary.Rel
set_option autoImplicit false
open IsaWitness.ModelIface IsaWitness.ModelIface.Summary
open Lean Meta Elab Term Command Tactic

meta def relName (f : Name) : Name := `IsaWitness.ModelIface.Summary.rel ++ f
meta def relLinkName (f : Name) : Name := `IsaWitness.ModelIface.Summary.relL ++ f

/-- `∀ xs, RespectsRel σ (f xs)` over all of `f`'s binders. -/
meta def relStmtOf (f σ : Expr) : MetaM Expr := do
  forallTelescope (← inferType f) fun xs _ => do
    mkForallFVars xs (← mkAppM ``RespectsRel #[σ, mkAppN f xs])

meta def relParts (t : Expr) : MetaM (Expr × Expr × Expr) := do
  unless t.isAppOfArity ``RespectsRel 3 do throwError "not a RespectsRel goal"
  return (t.getArg! 0, t.getArg! 1, t.getArg! 2)

/-- A call `c xs` of an assumed callee: `callRel` with its hypothesis, both `wf` lemmas and one
`LeB` `decide`. -/
elab "g_rknown" : tactic => withMainContext do
  let g ← getMainGoal
  let (α, τ, p) ← relParts (← instantiateMVars (← g.getType))
  let some n := p.getAppFn.constName? | throwError "no head"
  let sigN := sigName n
  let mut hyp? : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isForall && ty.getUsedConstants.contains sigN && ty.getUsedConstants.contains n &&
        ty.getUsedConstants.contains ``RespectsRel then
      hyp? := some d.toExpr; break
  let some h := hyp? | throwError "no hypothesis for callee {n}"
  let σ := Lean.mkConst sigN
  let leb ← mkEq (mkApp2 (Lean.mkConst ``FnSummary.LeB) σ τ) (Lean.mkConst ``Bool.true)
  g.assign (mkAppN (Lean.mkConst ``callRel) #[← lawsHyp, τ, σ, α, p, Lean.mkConst (wfName n),
    ← wfOf τ,
    mkAppN h p.getAppArgs, ← mkDecideProof leb])
  replaceMainGoal []

/-- Run a tactic on a fresh goal of type `ty`; the closed proof. -/
meta def proveBy (ty : Expr) (tac : TSyntax `tactic) : TacticM Expr := do
  let m ← mkFreshExprMVar ty
  -- `Tactic.run` turns error recovery back on, under which a failed nested `by` logs an error and
  -- leaves `sorry` instead of failing; so run without recovery and refuse any `sorry`
  let [] ← Lean.Elab.Tactic.run m.mvarId! (withoutRecover (evalTactic tac))
    | throwError "proveBy: goals left"
  let pf ← instantiateMVars m
  if pf.hasSorry || pf.hasMVar then throwError "proveBy: incomplete proof"
  return pf

/-- The per-kind lemma `<pfx>_<kind> k` for a bank reference `Regs.ref_<X> k`, if `r` is one. -/
meta def bankFact (pfx : String) (r : Expr) : MetaM (Option Expr) := do
  let r ← whnfR (← instantiateMVars r)
  let some c := r.getAppFn.constName? | return none
  let s := c.getString!
  unless c.getPrefix == ``ArmFull.Regs && s.startsWith "ref_" && r.getAppNumArgs == 1 do return none
  let nm := Name.str `IsaWitness.ModelIface.Summary.Rel s!"{pfx}_b{(s.drop 4).toString}"
  unless (← getEnv).contains nm do return none
  return some (mkApp (Lean.mkConst nm) r.getAppArgs[0]!)

/-- `RegReads r ls`: the kind lemma for a bank, `rfl`-copy for a single named field or GPR. -/
meta def regReads (r ls : Expr) : TacticM Expr := do
  if (← whnfR r).isConstOf ``ArmFull.Register.PSTATE then return Lean.mkConst ``reads_PSTATE
  if (← whnfR r).isConstOf ``ArmFull.Register._Z then return Lean.mkConst ``reads_Z
  if (← whnfR r).isConstOf ``ArmFull.Register._P then return Lean.mkConst ``reads_P
  if (← whnfR r).isAppOfArity ``ArmFull.Regs.ref_gpr 2 then
    return mkAppN (Lean.mkConst ``reads_gpr) (← whnfR r).getAppArgs
  if let some e ← bankFact "reads" r then return e
  let ty ← mkAppM ``RegReads #[r, ls]
  proveBy ty (← `(tactic| first
    | exact reads_of_copy _ fun _ _ => rfl
    | exact reads_of_copy _ fun _ _ => by simp [Loc.copy]
    | exact reads_of_copy _ fun _ _ => by
        simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self,
          Vector.set_set]))

/-- `RegSetAgree r ls`: the kind lemma for a bank, `rfl` for a single named field or GPR. -/
meta def regSetAgree (r ls : Expr) : TacticM Expr := do
  if (← whnfR r).isConstOf ``ArmFull.Register.PSTATE then return Lean.mkConst ``setAgree_PSTATE
  if (← whnfR r).isConstOf ``ArmFull.Register._Z then return Lean.mkConst ``setAgree_Z
  if (← whnfR r).isConstOf ``ArmFull.Register._P then return Lean.mkConst ``setAgree_P
  if (← whnfR r).isAppOfArity ``ArmFull.Regs.ref_gpr 2 then
    return mkAppN (Lean.mkConst ``setAgree_gpr) (← whnfR r).getAppArgs
  if let some e ← bankFact "setAgree" r then return e
  let ty ← mkAppM ``RegSetAgree #[r, ls]
  proveBy ty (← `(tactic| first
    | exact setAgree_of _ fun _ _ _ => rfl
    | exact setAgree_of _ fun _ _ _ => by simp [Loc.copy]
    | exact setAgree_of _ fun _ _ _ => by
        simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self,
          Vector.set_set]))

/-- A register read `readReg r`: `readRegRel` with `r`'s locations, `RegReads` and one rmask
`decide`. -/
elab "g_rrd" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, τ, p) ← relParts (← instantiateMVars (← g.getType))
  let some h := p.getAppFn.constName? | throwError "no head"
  unless readHeads.contains h do throwError "not a register read"
  let r := p.getAppArgs.back!
  let ls ← mkListLit (Lean.mkConst ``Loc) (← regLocs r).toList
  let hr ← regReads r ls
  let hm ← mkDecideProof (← mkEq (← mkAppM ``HAnd.hAnd #[← mkAppM ``maskOf #[ls],
    mkApp (Lean.mkConst ``FnSummary.rmask) τ]) (← mkAppM ``maskOf #[ls]))
  let pf ← mkAppM ``readRegRel #[← lawsHyp, r, ls, ← wfOf τ, hr, hm]
  unless ← isDefEq (← inferType pf) (← g.getType) do throwError "g_rrd: type mismatch"
  g.assign pf
  replaceMainGoal []

/-- A register write `writeReg r x`: `writeRegRel` with `RegSetCopy` and `RegSetAgree`. -/
elab "g_rwr" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, τ, p) ← relParts (← instantiateMVars (← g.getType))
  let some h := p.getAppFn.constName? | throwError "no head"
  unless writeHeads.contains h do throwError "not a register write"
  let args := p.getAppArgs
  let r := args[args.size - 2]!
  let x := args[args.size - 1]!
  let ls ← mkListLit (Lean.mkConst ``Loc) (← regLocs r).toList
  let pf ← mkAppOptM ``writeRegRel #[← lawsHyp, τ, none, r, x, ls, ← regSetCopy r ls,
    ← regSetAgree r ls]
  unless ← isDefEq (← inferType pf) (← g.getType) do throwError "g_rwr: type mismatch"
  g.assign pf
  replaceMainGoal []

/-- `pure a` at the goal's own type arguments (a head test first, never a unification against the
program). -/
elab "g_rpure" : tactic => withMainContext do
  let g ← getMainGoal
  let (α, τ, p) ← relParts (← instantiateMVars (← g.getType))
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  g.assign (mkAppN (Lean.mkConst ``pureRel) #[← lawsHyp, τ, α, p.getArg! 3])
  replaceMainGoal []

/-- The flattened relational table: the frame table's program steps with the relational rules. -/
meta def relAlts : TacticM (Array Syntax) := do
  return #[
    ← `(tactic| (ev_beta)),
    ← `(tactic| (g_rpure)),
    ← `(tactic| (ev_jp)),
    ← `(tactic| (ev_hyp2)),
    ← `(tactic| (g_rknown)),
    ← `(tactic| (g_rwr)),
    ← `(tactic| (g_rrd)),
    ← `(tactic| ((ev_head Bind.bind; refine bindRel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head ite; refine (relClosed g_L% _).ite' _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head dite;
                          refine (relClosed g_L% _).dite' _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
                          refine sailTryCatchRel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head ArmFull.sailTryCatch; refine armTryCatchRel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head EStateM.tryCatch; refine tryCatchRel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head WellFounded.Nat.fix;
                          refine (relClosed g_L% _).natFix _ _ (fun _ _ _ => ?_) _))),
    ← `(tactic| ((ev_head Functor.map; refine (relClosed g_L% _).map' _ _ ?_))),
    ← `(tactic| ((ev_head EStateM.throw; exact throwErrRel g_L% _))),
    ← `(tactic| ((ev_head ArmFull.sailThrow; exact armThrowRel g_L% _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailThrow;
                          unfold Sail.ConcurrencyInterfaceV1.PreSail.sailThrow;
                          exact throwErrRel g_L% _))),
    ← `(tactic| ((ev_head MonadExcept.throw; exact throwErrRel g_L% _))),
    ← `(tactic| ((ev_head MonadExceptOf.throw; exact throwErrRel g_L% _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
                          refine runMERel g_L% _ ?_))),
    ← `(tactic| ((ev_head ArmFull.SailME.run; refine runSMERel g_L% _ ?_))),
    ← `(tactic| ((ev_head run ArmFull.SailME.throw; exact throwSMERel g_L% _))),
    ← `(tactic| ((ev_head Eq.ndrec_symm; refine (relClosed g_L% _).ndrec _ _ ?_))),
    ← `(tactic| ((ev_head run Bind.bind; refine (relClosed g_L% _).bindE _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ite; refine (relClosed g_L% _).iteE _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head run dite;
                          refine (relClosed g_L% _).diteE _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head run Pure.pure; exact (relClosed g_L% _).pureE _))),
    ← `(tactic| ((ev_head run MonadExcept.throw; exact (relClosed g_L% _).throwE _))),
    ← `(tactic| ((ev_head run MonadExceptOf.throw; exact (relClosed g_L% _).throwE _))),
    ← `(tactic| ((ev_head run ExceptT.lift; refine (relClosed g_L% _).liftE _ ?_))),
    ← `(tactic| ((ev_head run MonadLiftT.monadLift; refine (relClosed g_L% _).monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run MonadLift.monadLift; refine (relClosed g_L% _).monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run liftM; refine (relClosed g_L% _).monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run Functor.map; refine (relClosed g_L% _).mapE _ _ ?_))),
    ← `(tactic| ((ev_head run Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE;
                          refine sailTryCatchERel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailTryCatchE;
                          refine sailTryCatchERel g_L% _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailUntilFuelM; refine (relClosed g_L% _).untilE _ _ _ _
                          (fun _ => ?_) (fun _ => ?_) (fuelOutRel g_L%)))),
    ← `(tactic| ((ev_head run ArmFull.sailWhileFuelM; refine (relClosed g_L% _).whileE _ _ _ _
                          (fun _ => ?_) (fun _ => ?_) (fuelOutRel g_L%)))),
    ← `(tactic| ((ev_head ArmFull.sailUntilFuelM; refine (relClosed g_L% _).until' _ _ _ _
                          (fun _ => ?_) (fun _ => ?_) (fuelOutRel g_L%)))),
    ← `(tactic| ((ev_head ArmFull.sailWhileFuelM; refine (relClosed g_L% _).while' _ _ _ _
                          (fun _ => ?_) (fun _ => ?_) (fuelOutRel g_L%)))),
    ← `(tactic| ((ev_head run ForIn.forIn; first
                          | refine (relClosed g_L% _).forInIntE _ _ _ (fun _ _ => ?_)
                          | refine (relClosed g_L% _).forInListE _ _ _ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_head ForIn.forIn; first
                          | refine (relClosed g_L% _).forInInt _ _ _ (fun _ _ => ?_)
                          | refine (relClosed g_L% _).forInList _ _ _ (fun _ _ => ?_)))),
    ← `(tactic| ((ev_casesOn))),
    ← `(tactic| ((ev_cases))),
    ← `(tactic| (ev_asrun)),
    ← `(tactic| (exact pureRel g_L% _)),
    ← `(tactic| (exact logEventRel g_L% _)),
    ← `(tactic| (exact occLabelRel g_L% _)),
    ← `(tactic| (exact chooseAtRel g_L% _ _)),
    ← `(tactic| (exact chooseRel g_L% _)),
    ← `(tactic| (exact assertRel g_L% _ _)),
    ← `(tactic| (exact pickRel g_L% _ _)),
    ← `(tactic| (exact rangeRel g_L% _ _ _)),
    ← `(tactic| (exact realRel g_L% _)),
    ← `(tactic| (exact sqrtRel g_L% _)),
    ← `(tactic| (exact memReadRel g_L% _)),
    ← `(tactic| (exact memWriteRel g_L% _)),
    ← `(tactic| (exact writeBytesRel g_L% _ _)),
    ← `(tactic| (exact writeByteRel g_L% _ _)),
    ← `(tactic| (exact throwRel g_L% _)),
    ← `(tactic| ((ev_unfold_head))),
    ← `(tactic| ((subst_vars; dsimp -zeta only [Eq.ndrec_symm]))),
    ← `(tactic| (exact pureRel g_L% _))]

/-- `g_rrel% f`: `∀ xs, RespectsRel sig.f (f xs)`. -/
elab "g_rrel% " f:ident : term => do
  let n := f.getId
  relStmtOf (← mkConstWithLevelParams n) (Lean.mkConst (sigName n))

/-- `g_rrow% V f`: `∀ xs, Row V (f xs)`. -/
elab "g_rrow% " v:ident f:ident : term => do
  let n := f.getId
  let V ← elabTerm v none
  forallTelescope (← inferType (← mkConstWithLevelParams n)) fun xs _ => do
    mkForallFVars xs (← mkAppM ``Row #[V, mkAppN (← mkConstWithLevelParams n) xs])

/-- `g_rrowc% R f`: the closed-V row (D652), `∀ xs, ∀ V ⊇ R, BitClosed V → Row V (f xs)`. -/
elab "g_rrowc% " r:ident f:ident : term => do
  let n := f.getId
  let R ← elabTerm r none
  forallTelescope (← inferType (← mkConstWithLevelParams n)) fun xs _ => do
    let body ← withLocalDeclD `V (← mkAppM ``List #[Lean.mkConst ``Loc]) fun V => do
      let sub ← withLocalDeclD `l (Lean.mkConst ``Loc) fun l => do
        mkForallFVars #[l] (← mkArrow (← mkAppM ``Membership.mem #[R, l])
          (← mkAppM ``Membership.mem #[V, l]))
      mkForallFVars #[V] (← mkArrow sub (← mkArrow (← mkAppM ``BitClosed #[V])
        (← mkAppM ``Row #[V, mkAppN (← mkConstWithLevelParams n) xs])))
    mkForallFVars xs body

/-- The relational table's fast paths: `bindRel` and `Closed.bindE` through `relClosed`. -/
meta def relFast : Array FastRule :=
  #[.bind 7 false (return mkApp (mkConst ``bindRel) (← lawsHyp)),
    .bind 24 true do
      let C := mkApp2 (mkConst ``relClosed) (← lawsHyp) (← mkFreshExprMVar (mkConst ``FnSummary))
      mkAppOptM ``Closed.bindE #[none, some C]]

/-- Replay a literal rule-index script over the relational table, depth-first; never a search. -/
elab "g_rreplay " "#[" ks:num,* "]" : tactic => do
  let r ← IO.mkRef (ks.getElems.toList.map (·.getNat))
  let rec ← IO.mkRef (#[] : Array Nat)
  -- as the recorder runs: without error recovery, so a failing `first` branch is a failure
  let gs ← withoutRecover <| walk (← relAlts) (← getMainGoal) rec (some r) relFast
  unless (← r.get).isEmpty do throwError "g_rreplay: script longer than the proof"
  setGoals gs

/-- The statement of `rel.f`:
`∀ L, (∀ ys, RespectsRel sig.c (c ys)) → … → ∀ xs, RespectsRel sig.f (f xs)`. -/
meta def relType (f : Name) (cs : Array Name) : MetaM Expr := do
  let body ← relStmtOf (← mkConstWithLevelParams f) (Lean.mkConst (sigName f))
  let hs ← cs.mapM fun c => do relStmtOf (← mkConstWithLevelParams c) (Lean.mkConst (sigName c))
  withLocalDeclD `L (Lean.mkConst ``FLaws) fun L => do
    mkForallFVars #[L] (hs.foldr (fun h acc => Lean.mkForall `hc .default h acc) body)

meta def proveRel (f : Name) (cs : Array Name) (body : TacticM Unit) : TermElabM Unit := do
  let ty ← relType f cs
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let fI : TSyntax `ident := mkCIdent f
  let gs ← Tactic.run m.mvarId! (do evalTactic (← `(tactic| (intros; g_unfold $fI))); body)
  unless gs.isEmpty do throwError "rel.{f}: {gs.length} goal(s) left"
  let pf ← instantiateMVars m
  if pf.hasMVar then throwError "rel.{f}: proof has metavariables"
  if pf.hasSorry then throwError "rel.{f}: proof has sorry"
  addDecl <| Declaration.thmDecl { name := relName f, levelParams := [], type := ty, value := pf }

/-- The recorder's walk (`walk` in record mode) that also keeps the first goal no rule closes: the
deepest failure, which backtracking would otherwise hide. -/
meta partial def relRecWalk (as : Array Syntax) (g : MVarId) (rec : IO.Ref (Array Nat))
    (fail : IO.Ref (Option MessageData)) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  for i in [0:as.size] do
    let s ← saveState
    -- the script is an `IO.Ref`, which `restore` does not roll back: cut it back by hand, or a
    -- rule that applied but whose subgoals then failed would stay in the recorded script
    let n0 := (← rec.get).size
    setGoals [g]
    try
      withoutRecover (evalTactic as[i]!)
      let gs ← getUnsolvedGoals
      rec.modify (·.push i)
      let mut out := []
      for g' in gs do out := out ++ (← relRecWalk as g' rec fail)
      return out
    catch _ =>
      s.restore
      rec.modify (·.shrink n0)
  if (← fail.get).isNone then
    fail.set (some m!"{indentExpr (← instantiateMVars (← g.getType))}")
  throwError "g_rrec: no rule applies"

/-- Recorder (generator record step only): for each listed function, record its relational script
and append `fn ok|FAIL|BUDGET callees script ms` to `$G_REC_OUT`. -/
elab "#g_rrec " "[" fs:ident,* "]" : command => withGenOptions do
  let some out ← IO.getEnv "G_REC_OUT" | throwError "g_rrec: G_REC_OUT unset"
  -- per-function heartbeat budget (thousands), so one slow function cannot exhaust a batch
  let hb := ((← IO.getEnv "G_REL_HB").bind String.toNat?).getD 0
  for f in fs.getElems do
    let n := f.getId
    let cs ← liftTermElabM (cited n)
    let rec ← IO.mkRef (#[] : Array Nat)
    let t0 ← IO.monoMsNow
    let fail ← IO.mkRef (none : Option MessageData)
    let st ← try
        liftTermElabM <| withCurrHeartbeats <| withTheReader Core.Context
          (fun c => if hb == 0 then c else { c with maxHeartbeats := hb * 1000 }) <|
          proveRel n cs do
            let gs ← relRecWalk (← relAlts) (← getMainGoal) rec fail
            setGoals gs
        pure "ok"
      catch e =>
        let msg ← e.toMessageData.toString
        logWarning m!"g_rrec: {n}: {msg}\nfirst stuck goal:{(← fail.get).getD m!" none"}"
        pure (if (msg.splitOn "heartbeats").length > 1 then "BUDGET" else "FAIL")
    let h ← IO.FS.Handle.mk out .append
    let csT := ",".intercalate (cs.toList.map toString)
    let ksT := ",".intercalate ((← rec.get).toList.map toString)
    h.putStrLn s!"{n}\t{st}\t{csT}\t{ksT}\t{(← IO.monoMsNow) - t0}"

end IsaWitness.ModelIface.Summary.Rel
