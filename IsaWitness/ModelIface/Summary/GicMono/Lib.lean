/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Summary.GicMono.Rules
public import IsaWitness.ModelIface.Summary.Frame.Kit
public meta import Lean
public meta import IsaWitness.ModelIface.Core.Tools.Replay
public section
/-!
# ModelIface GicMono: replay engine (O16)

Replays the recorded `inputs/modeliface_g/frame.tsv` rule-index scripts over `GicPendingMono`
using the exact same 72-entry rule table indices as `Summary.Frame.Lib` of v0.31, which recorded them.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option Elab.async false
namespace IsaWitness.ModelIface.Summary.GicMono
set_option autoImplicit false
open Lean Meta Elab Term Command Tactic
open IsaWitness.Replay (FastRule)
open IsaWitness.ModelIface.Summary (goalProgram)

/-- `∀ xs, GicPendingMono (f xs)` over all of `f`'s binders. -/
meta def stmtOf (f : Expr) : MetaM Expr := do
  forallTelescope (← inferType f) fun xs _ => do
    mkForallFVars xs (← mkAppM ``GicPendingMono #[mkAppN f xs])

/-- Extract `(α, p)` from `@GicPendingMono α p`. -/
meta def monoParts (t : Expr) : MetaM (Expr × Expr) := do
  unless t.isAppOfArity ``GicPendingMono 2 do throwError "not a GicPendingMono goal"
  return (t.getArg! 0, t.getArg! 1)

elab "gm_pure" : tactic => withMainContext do
  let g ← getMainGoal
  let (α, p) ← monoParts (← instantiateMVars (← g.getType))
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  g.assign (mkAppN (Lean.mkConst ``pureG) #[α, p.getArg! 3])
  replaceMainGoal []

elab "gm_known" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p) ← monoParts t
  let some n := p.getAppFn.constName? | throwError "no head"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isForall && ty.getUsedConstants.contains ``GicPendingMono &&
        ty.getUsedConstants.contains n then
      let pf := mkAppN d.toExpr p.getAppArgs
      if ← isDefEq (← inferType pf) t then
        g.assign pf
        replaceMainGoal []
        return
  throwError "gm_known: no hypothesis for callee {n}"

meta def writeHeads : Array Name :=
  #[``Sail.ConcurrencyInterfaceV1.PreSail.writeReg, ``ArmFull.writeReg]

elab "gm_wr" : tactic => withMainContext do
  let g ← getMainGoal
  let (_, p) ← monoParts (← instantiateMVars (← g.getType))
  let some h := p.getAppFn.constName? | throwError "gm_wr: no head"
  unless writeHeads.contains h do throwError "gm_wr: not a register write"
  let args := p.getAppArgs
  let r := args[args.size - 2]!
  let x := args[args.size - 1]!
  let α ← inferType x
  let pf ← match r.getAppFn.constName? with
    | some ``ArmFull.Register.__GIC_Pending =>
      let noneE := mkApp (Lean.mkConst ``Option.none [Level.zero])
        (Lean.mkConst ``ArmFull.InterruptID)
      unless ← isDefEq x noneE do throwError "gm_wr: non-none write to __GIC_Pending"
      pure (Lean.mkConst ``writeRegGicNone)
    | some ``ArmFull.Register.__GIC_Active =>
      pure (mkApp (Lean.mkConst ``writeRegGicActive) x)
    | _ =>
      let reflPf ← withLocalDeclD `regs (Lean.mkConst ``ArmFull.Regs) fun regs => do
        let lhs := mkApp4 (Lean.mkConst ``Sail.ConcurrencyInterfaceV1.RegisterRef.get [])
          (Lean.mkConst ``ArmFull.Regs)
          (mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``ArmFull.InterruptID))
          (Lean.mkConst ``ArmFull.Register.__GIC_Pending)
          (mkApp5 (Lean.mkConst ``Sail.ConcurrencyInterfaceV1.RegisterRef.set [])
            (Lean.mkConst ``ArmFull.Regs) α r x regs)
        mkLambdaFVars #[regs] (mkApp2 (Lean.mkConst ``Eq.refl [1])
          (mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``ArmFull.InterruptID)) lhs)
      pure (mkAppN (Lean.mkConst ``writeRegOther) #[α, r, x, reflPf])
  unless ← isDefEq (← inferType pf) (← g.getType) do throwError "gm_wr: type mismatch"
  g.assign pf
  replaceMainGoal []

macro "gm_forinE" : tactic => `(tactic| first
  | refine forInIntE _ _ _ (fun _ _ => ?_)
  | refine forInListE _ _ _ (fun _ _ => ?_))

macro "gm_forinG" : tactic => `(tactic| first
  | refine forInIntG _ _ _ (fun _ _ => ?_)
  | refine forInListG _ _ _ (fun _ _ => ?_))

macro "gm_unfold " f:ident : tactic => `(tactic| first
  | (delta $f:ident; ev_head WellFounded.Nat.fix)
  | (delta $f:ident; ev_head_unary)
  | unfold $f:ident)

elab "gm_hyp2" : tactic => withMainContext do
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

/-- Rule table with the indices 0..71 of `Summary.Frame.Lib.alts` in v0.31. -/
meta def alts : TacticM (Array Syntax) := do
  return #[
    ← `(tactic| (ev_beta)),
    ← `(tactic| (gm_pure)),
    ← `(tactic| (ev_jp)),
    ← `(tactic| (gm_hyp2)),
    ← `(tactic| (gm_known)),
    ← `(tactic| (gm_wr)),
    ← `(tactic| ((ev_head Bind.bind; refine bindG _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head ite; refine iteG _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
                          refine sailTryCatchG _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head ArmFull.sailTryCatch; refine armTryCatchG _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head WellFounded.Nat.fix; refine natFixG _ _ (fun _ _ _ => ?_) _))),
    ← `(tactic| ((ev_head dite; refine diteG _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head Functor.map; refine mapG _ _ ?_))),
    ← `(tactic| ((ev_head Pure.pure; exact pureG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact readRegG _))),
    ← `(tactic| ((ev_head EStateM.throw; exact throwG _))),
    ← `(tactic| ((ev_head MonadExcept.throw; exact throwG _))),
    ← `(tactic| ((ev_head MonadExceptOf.throw; exact throwG _))),
    ← `(tactic| ((ev_head ArmFull.sailThrow; exact armThrowG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailThrow;
                          unfold Sail.ConcurrencyInterfaceV1.PreSail.sailThrow; exact throwG _))),
    ← `(tactic| ((ev_head EStateM.tryCatch; refine tryCatchG _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact logEventG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact occLabelG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact chooseAtG _ _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact chooseG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact memReadG _))),
    ← `(tactic| ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
                          refine runME _ ?_))),
    ← `(tactic| ((ev_head Eq.ndrec_symm; refine ndrecG _ _ ?_))),
    ← `(tactic| ((ev_head run Bind.bind; refine bindE _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ite; refine iteE _ _ _ ?_ ?_))),
    ← `(tactic| ((ev_head run dite; refine diteE _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head run Pure.pure; exact pureE _))),
    ← `(tactic| ((ev_head run MonadExcept.throw; exact throwE _))),
    ← `(tactic| ((ev_head run MonadExceptOf.throw; exact throwE _))),
    ← `(tactic| ((ev_head run ExceptT.lift; refine liftE _ ?_))),
    ← `(tactic| ((ev_head run MonadLiftT.monadLift; refine monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run MonadLift.monadLift; refine monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run liftM; refine monadLiftE _ ?_))),
    ← `(tactic| ((ev_head run Functor.map; refine mapE _ _ ?_))),
    ← `(tactic| ((ev_head run Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE;
                          refine sailTryCatchE _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailTryCatchE;
                          refine sailTryCatchE _ _ ?_ (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailUntilFuelM;
                          refine untilE _ _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ArmFull.sailWhileFuelM;
                          refine whileE _ _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head ArmFull.sailUntilFuelM;
                          refine untilG _ _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head ArmFull.sailWhileFuelM;
                          refine whileG _ _ _ _ (fun _ => ?_) (fun _ => ?_)))),
    ← `(tactic| ((ev_head run ForIn.forIn; gm_forinE))),
    ← `(tactic| ((ev_head ForIn.forIn; gm_forinG))),
    ← `(tactic| ((ev_casesOn))),
    ← `(tactic| ((ev_cases))),
    ← `(tactic| ((ev_head ArmFull.SailME.run; refine runSME _ ?_))),
    ← `(tactic| ((ev_head run ArmFull.SailME.throw; exact throwSME _))),
    ← `(tactic| (ev_asrun)),
    ← `(tactic| (exact readRegG _)),
    ← `(tactic| (exact logEventG _)),
    ← `(tactic| (exact occLabelG _)),
    ← `(tactic| (exact chooseAtG _ _)),
    ← `(tactic| (exact chooseG _)),
    ← `(tactic| (exact pureG _)),
    ← `(tactic| (exact throwG _)),
    ← `(tactic| (exact throwG _)),
    ← `(tactic| (exact throwG _)),
    ← `(tactic| (exact assertG _ _)),
    ← `(tactic| (exact pickG _ _)),
    ← `(tactic| (exact rangeG _ _ _)),
    ← `(tactic| (exact realG _)),
    ← `(tactic| (exact sqrtG _)),
    ← `(tactic| (exact memReadG _)),
    ← `(tactic| (exact memWriteG _)),
    ← `(tactic| (exact writeBytesG _ _ _)),
    ← `(tactic| (exact writeByteG _ _)),
    ← `(tactic| ((ev_unfold_head))),
    ← `(tactic| ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])))]

meta def gmFast : Array FastRule :=
  #[.bind 6 false (return mkConst ``bindG),
    .bind 28 true (return mkConst ``bindE)]

elab "gm_respF% " f:ident : term => do
  let n := `ArmFull.Functions ++ f.getId
  stmtOf (← mkConstWithLevelParams n)

elab "gm_unfoldF " f:ident : tactic => do
  let fI : TSyntax `ident := mkCIdent (`ArmFull.Functions ++ f.getId)
  evalTactic (← `(tactic| gm_unfold $fI))

elab "gm_replay " "#[" ks:num,* "]" : tactic => do
  setGoals (← IsaWitness.Replay.replay (← alts) (ks.getElems.toList.map (·.getNat)) gmFast)

end IsaWitness.ModelIface.Summary.GicMono
