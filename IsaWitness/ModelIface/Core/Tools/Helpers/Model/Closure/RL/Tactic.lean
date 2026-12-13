module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.RL, moved
-- verbatim. Its lemma names resolve where the tactic is used (no Core.P import).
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
      | (ev_head ite; refine iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch; refine sailTryCatchG $C _ _ ?_
           (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch; refine armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix; refine natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite; refine diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; refine ($C).readReg _ ?_; $reg)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($C).choose _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite; refine diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact pureE $C _)
      | (ev_head run MonadExcept.throw; exact throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact throwE $C _)
      | (ev_head run ExceptT.lift; refine liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine monadLiftE $C _ ?_)
      | (ev_head run liftM; refine monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM; refine untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM; refine whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM; refine untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM; refine whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine forInIntE $C _ _ _ (fun _ _ => ?_) | refine forInListE $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine forInIntG $C _ _ _ (fun _ _ => ?_) | refine forInListG $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact throwSME $C _)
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
      | exact assertG $C _ _
      | exact pickG $C _ _
      | exact rangeG $C _ _ _
      | exact realG $C _
      | exact sqrtG $C _
      | exact memWriteG $C _
      | exact writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)

end IsaWitness.Std.Kit.Closure.RL
end
