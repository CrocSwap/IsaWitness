/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public meta import IsaWitness.ModelIface.Core.Tools.Replay
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep

/-! # Replay of the `write_keep_tac` propGen scripts

Ported with tools/modeliface_step/gen_wk_replay.py. `wk_replay K A` replays the script
`#replay_table` loaded for the declaration over `write_keep_tac K A`'s alternatives, with
`rl_heads`/`rl_prims` flattened (62 in all, in the same order). `wk_rec K A` records
it (porting step). The fast rules (bind, ite over `K.closed`) are registered under `wk_<K>` by
each call: `K` is a constant of the calling module. -/

namespace IsaWitness.Std.Kit.Closure.WKeep
public section

open Lean Elab Tactic in
/-- `write_keep_tac`'s alternatives for `closed`, `iff`, `pfx`, as syntax of this module
(the three identifiers are the caller's). -/
meta def wkAlts (closed iff pfx : Ident) : TacticM (Array Syntax) := do
  let s ← `(tactic| replay_named [
    (ev_beta),
    (rl_pure $closed),
    (ev_jp),
    (ev_hyp),
    ((ev_head Bind.bind; refine ($closed).bind _ _ ?_ (fun _ => ?_))),
    ((ev_head ite; refine IsaWitness.Std.Kit.Closure.RL.iteG $closed _ _ _ ?_ ?_)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch; refine
        IsaWitness.Std.Kit.Closure.RL.sailTryCatchG $closed _ _ ?_ (fun _ => ?_))),
    ((ev_head ArmFull.sailTryCatch; refine IsaWitness.Std.Kit.Closure.RL.armTryCatchG $closed _ _ ?_
        (fun _ => ?_))),
    ((ev_head WellFounded.Nat.fix; refine IsaWitness.Std.Kit.Closure.RL.natFixG $closed _ _ (fun _ _
        _ => ?_) _)),
    ((ev_head dite; refine IsaWitness.Std.Kit.Closure.RL.diteG $closed _ _ _ (fun _ => ?_) (fun _ =>
        ?_))),
    ((ev_head Functor.map; refine IsaWitness.Std.Kit.Closure.RL.mapG $closed _ _ ?_)),
    ((ev_head Pure.pure; exact ($closed).pure _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; refine ($closed).readReg _ ?_; wk_reg)),
    ((ev_head EStateM.throw; exact ($closed).throw _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($closed).logEvent _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($closed).occLabel _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($closed).chooseAt _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($closed).choose _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine
        IsaWitness.Std.Kit.Closure.RL.runME $closed _ ?_)),
    ((ev_head Eq.ndrec_symm; refine IsaWitness.Std.Kit.Closure.RL.ndrecG $closed _ _ ?_)),
    ((ev_head run Bind.bind; refine IsaWitness.Std.Kit.Closure.RL.bindE $closed _ _ ?_ (fun _ =>
        ?_))),
    ((ev_head run ite; refine IsaWitness.Std.Kit.Closure.RL.iteE $closed _ _ _ ?_ ?_)),
    ((ev_head run dite; refine IsaWitness.Std.Kit.Closure.RL.diteE $closed _ _ _ (fun _ => ?_) (fun
        _ => ?_))),
    ((ev_head run Pure.pure; exact IsaWitness.Std.Kit.Closure.RL.pureE $closed _)),
    ((ev_head run MonadExcept.throw; exact IsaWitness.Std.Kit.Closure.RL.throwE $closed _)),
    ((ev_head run MonadExceptOf.throw; exact IsaWitness.Std.Kit.Closure.RL.throwE $closed _)),
    ((ev_head run ExceptT.lift; refine IsaWitness.Std.Kit.Closure.RL.liftE $closed _ ?_)),
    ((ev_head run MonadLiftT.monadLift; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $closed _
        ?_)),
    ((ev_head run MonadLift.monadLift; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $closed _
        ?_)),
    ((ev_head run liftM; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $closed _ ?_)),
    ((ev_head run Functor.map; refine IsaWitness.Std.Kit.Closure.RL.mapE $closed _ _ ?_)),
    ((ev_head run ArmFull.sailUntilFuelM; refine IsaWitness.Std.Kit.Closure.RL.untilE $closed _ _ _
        _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head run ArmFull.sailWhileFuelM; refine IsaWitness.Std.Kit.Closure.RL.whileE $closed _ _ _
        _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head ArmFull.sailUntilFuelM; refine IsaWitness.Std.Kit.Closure.RL.untilG $closed _ _ _ _
        (fun _ => ?_) (fun _ => ?_))),
    ((ev_head ArmFull.sailWhileFuelM; refine IsaWitness.Std.Kit.Closure.RL.whileG $closed _ _ _ _
        (fun _ => ?_) (fun _ => ?_))),
    ((ev_head run ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.RL.forInIntE $closed _ _ _ (fun _ _ => ?_) |
              refine IsaWitness.Std.Kit.Closure.RL.forInListE $closed _ _ _ (fun _ _ => ?_))),
    ((ev_head ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.RL.forInIntG $closed _ _ _ (fun _ _ => ?_) |
              refine IsaWitness.Std.Kit.Closure.RL.forInListG $closed _ _ _ (fun _ _ => ?_))),
    ((ev_casesOn)),
    ((ev_cases)),
    ((ev_head ArmFull.SailME.run; refine IsaWitness.Std.Kit.Closure.RL.runSME $closed _ ?_)),
    ((ev_head run ArmFull.SailME.throw; exact IsaWitness.Std.Kit.Closure.RL.throwSME $closed _)),
    (ev_asrun),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; rw [$iff:ident]; refine
        IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)),
    ((ev_head ArmFull.writeReg; unfold ArmFull.writeReg; rw [$iff:ident]; refine
        IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)),
    (ev_known $pfx),
    ((refine ($closed).readReg _ ?_; wk_reg)),
    (exact ($closed).logEvent _),
    (exact ($closed).occLabel _),
    (exact ($closed).chooseAt _ _),
    (exact ($closed).choose _),
    (exact ($closed).throw _),
    (exact ($closed).pure _),
    (exact IsaWitness.Std.Kit.Closure.RL.assertG $closed _ _),
    (exact IsaWitness.Std.Kit.Closure.RL.pickG $closed _ _),
    (exact IsaWitness.Std.Kit.Closure.RL.rangeG $closed _ _ _),
    (exact IsaWitness.Std.Kit.Closure.RL.realG $closed _),
    (exact IsaWitness.Std.Kit.Closure.RL.sqrtG $closed _),
    (exact IsaWitness.Std.Kit.Closure.RL.memWriteG $closed _),
    (exact IsaWitness.Std.Kit.Closure.RL.writeBytesG $closed _ _ _),
    (exact ($closed).writeByte _ _),
    ((ev_unfold_head)),
    ((subst_vars; dsimp -zeta only [Eq.ndrec_symm]))])
  return s.raw[2].getSepArgs

open Lean Meta IsaWitness.Replay in
/-- The fast rules of `K.closed` (`closed` its full name). -/
meta def wkFast (closed : Name) : Array FastRule :=
  let c : MetaM Expr := mkConstWithFreshMVarLevels closed
  #[FastRule.bind 4 false (do mkAppM ``IsaWitness.Std.Kit.Closure.RL.ClosedRL.bind #[← c]),
    { idx := 5, isRun := false, head := ``ite, goals := [(1, 0), (0, 0)],
      rule := do mkAppM ``IsaWitness.Std.Kit.Closure.RL.iteG #[← c] }]

syntax (name := wkRec) "wk_rec " ident ident : tactic
syntax (name := wkReplay) "wk_replay " ident ident : tactic

open Lean Elab Tactic in
/-- `K.closed`, `K.iff`, `A` as the caller wrote them; the table tag `wk_<K>`. -/
meta def wkArgs (stx : Syntax) : TacticM (Name × Array Syntax) := do
  let k := stx[1].getId
  let closed := mkIdent (k ++ `closed)
  let alts ← wkAlts closed (mkIdent (k ++ `iff)) ⟨stx[2]⟩
  let tag := Name.mkSimple ("wk_" ++ (k.toString.replace "." "_"))
  let full ← realizeGlobalConstNoOverload closed
  IsaWitness.Replay.registerFast tag (wkFast full)
  return (tag, alts)

open Lean Elab Tactic in
/-- The record walk saves and restores the state around every alternative: the porting step
gets the 1600000 heartbeats of v10's costly propGen functions. -/
@[tactic wkRec] meta def evalWkRec : Tactic := fun stx => do
  let (tag, alts) ← wkArgs stx
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 1600000 * 1000 }) do
    let d ← IsaWitness.Replay.currentDecl
    let (ks, gs) ← IsaWitness.Replay.record alts .keep
    logInfo m!"replay_entry {tag} ({d}, {IsaWitness.Replay.scriptLit ks})"
    setGoals gs

open Lean Elab Tactic in
@[tactic wkReplay] meta def evalWkReplay : Tactic := fun stx => do
  let (_, alts) ← wkArgs stx
  evalTactic (Syntax.node .none ``IsaWitness.Replay.replayNamed #[mkAtom "replay_named ",
    mkAtom "[", mkNullNode (mkSepArray alts (mkAtom ",")), mkAtom "]"])

end
end IsaWitness.Std.Kit.Closure.WKeep
