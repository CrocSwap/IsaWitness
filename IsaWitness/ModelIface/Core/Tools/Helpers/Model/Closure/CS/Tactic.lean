module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.CS, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.CS

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after
a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but
the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "cs_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``ClosedCS 1 do throwError "not a ClosedCS proof"
  let pf := mkAppN (mkConst ``ClosedCS.pure) #[cTy.appArg!, cE, p.getArg! 2, p.getArg! 3]
  g.assign pf
  replaceMainGoal []

set_option hygiene false in
/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "cs_heads " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| cs_heads $C) => `(tactic| first
      | ev_beta
      | cs_pure $C
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine ($C).bind _ _ ?_ (fun _ => ?_))
      | (ev_head ite; refine IsaWitness.Std.Kit.Closure.CS.iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.CS.sailTryCatchG $C _ _ ?_
           (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.CS.armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix;
         refine IsaWitness.Std.Kit.Closure.CS.natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite;
         refine IsaWitness.Std.Kit.Closure.CS.diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine IsaWitness.Std.Kit.Closure.CS.mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ($C).readReg _)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact ($C).memRead _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
         refine IsaWitness.Std.Kit.Closure.CS.runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine IsaWitness.Std.Kit.Closure.CS.ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine IsaWitness.Std.Kit.Closure.CS.bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine IsaWitness.Std.Kit.Closure.CS.iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite;
         refine IsaWitness.Std.Kit.Closure.CS.diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact IsaWitness.Std.Kit.Closure.CS.pureE $C _)
      | (ev_head run MonadExcept.throw; exact IsaWitness.Std.Kit.Closure.CS.throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact IsaWitness.Std.Kit.Closure.CS.throwE $C _)
      | (ev_head run ExceptT.lift; refine IsaWitness.Std.Kit.Closure.CS.liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine IsaWitness.Std.Kit.Closure.CS.monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine IsaWitness.Std.Kit.Closure.CS.monadLiftE $C _ ?_)
      | (ev_head run liftM; refine IsaWitness.Std.Kit.Closure.CS.monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine IsaWitness.Std.Kit.Closure.CS.mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.CS.untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.CS.whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.CS.untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.CS.whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.CS.forInIntE $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.CS.forInListE $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.CS.forInIntG $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.CS.forInListG $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine IsaWitness.Std.Kit.Closure.CS.runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact IsaWitness.Std.Kit.Closure.CS.throwSME $C _)
      | ev_asrun)

set_option hygiene false in
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "cs_prims " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| cs_prims $C) => `(tactic| first
      | exact ($C).readReg _
      | exact ($C).logEvent _
      | exact ($C).occLabel _
      | exact ($C).chooseAt _ _
      | exact ($C).throw _
      | exact ($C).pure _
      | exact IsaWitness.Std.Kit.Closure.CS.assertG $C _ _
      | exact IsaWitness.Std.Kit.Closure.CS.pickG $C _ _
      | exact IsaWitness.Std.Kit.Closure.CS.rangeG $C _ _ _
      | exact IsaWitness.Std.Kit.Closure.CS.realG $C _
      | exact IsaWitness.Std.Kit.Closure.CS.sqrtG $C _
      | exact ($C).memRead _
      | exact IsaWitness.Std.Kit.Closure.CS.memWriteG $C _
      | exact IsaWitness.Std.Kit.Closure.CS.writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)

end IsaWitness.Std.Kit.Closure.CS
end
