module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.RL, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Defs.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.RL

set_option hygiene false in
macro_rules
  | `(tactic| rl_heads $C resolving $reg) => `(tactic| first
      | ev_beta
      | rl_pure $C
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine ($C).bind _ _ ?_ (fun _ => ?_))
      | (ev_head ite; refine IsaWitness.Std.Kit.Closure.RL.iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.RL.sailTryCatchG $C _ _ ?_
           (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.RL.armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix;
         refine IsaWitness.Std.Kit.Closure.RL.natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite;
         refine IsaWitness.Std.Kit.Closure.RL.diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine IsaWitness.Std.Kit.Closure.RL.mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; refine ($C).readReg _ ?_; $reg)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($C).choose _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
         refine IsaWitness.Std.Kit.Closure.RL.runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine IsaWitness.Std.Kit.Closure.RL.ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine IsaWitness.Std.Kit.Closure.RL.bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine IsaWitness.Std.Kit.Closure.RL.iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite;
         refine IsaWitness.Std.Kit.Closure.RL.diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact IsaWitness.Std.Kit.Closure.RL.pureE $C _)
      | (ev_head run MonadExcept.throw; exact IsaWitness.Std.Kit.Closure.RL.throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact IsaWitness.Std.Kit.Closure.RL.throwE $C _)
      | (ev_head run ExceptT.lift; refine IsaWitness.Std.Kit.Closure.RL.liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $C _ ?_)
      | (ev_head run liftM; refine IsaWitness.Std.Kit.Closure.RL.monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine IsaWitness.Std.Kit.Closure.RL.mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.RL.untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.RL.whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.RL.untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.RL.whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.RL.forInIntE $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.RL.forInListE $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.RL.forInIntG $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.RL.forInListG $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine IsaWitness.Std.Kit.Closure.RL.runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact IsaWitness.Std.Kit.Closure.RL.throwSME $C _)
      | ev_asrun)

set_option hygiene false in
macro_rules
  | `(tactic| rl_prims $C resolving $reg) => `(tactic| first
      | (refine ($C).readReg _ ?_; $reg)
      | exact ($C).logEvent _
      | exact ($C).occLabel _
      | exact ($C).chooseAt _ _
      | exact ($C).choose _
      | exact ($C).throw _
      | exact ($C).pure _
      | exact IsaWitness.Std.Kit.Closure.RL.assertG $C _ _
      | exact IsaWitness.Std.Kit.Closure.RL.pickG $C _ _
      | exact IsaWitness.Std.Kit.Closure.RL.rangeG $C _ _ _
      | exact IsaWitness.Std.Kit.Closure.RL.realG $C _
      | exact IsaWitness.Std.Kit.Closure.RL.sqrtG $C _
      | exact IsaWitness.Std.Kit.Closure.RL.memWriteG $C _
      | exact IsaWitness.Std.Kit.Closure.RL.writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)

end IsaWitness.Std.Kit.Closure.RL
end
