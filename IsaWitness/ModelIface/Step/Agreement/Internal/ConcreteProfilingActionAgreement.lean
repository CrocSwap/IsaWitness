/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.IsbProfileRun
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteProfilingActionAgreement
open Sail ArmFull IsaWitness.Std.UserView ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
public section

abbrev InScope {α : Type} (p : SailM α) := Agreement [] p

macro "profilingActionStep" : tactic =>
  `(tactic| repeat' scoped_system_step [] leaf
    IsaWitness.Std.UserView.ConcreteProfilingActionAgreement.Leaf member
        (fail "no additional named reads"))

end
end IsaWitness.Std.UserView.ConcreteProfilingActionAgreement

open IsaWitness.Std.UserView.ConcreteProfilingActionAgreement
    IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.ConcreteProfilingActionAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_slice ArmFull.Functions.SPESampleExtendedLoadStore using InScope
  as IsaWitness.Std.UserView.ConcreteProfilingActionAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteSystemAgreement.Leaf,
           IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
               IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 18 by profilingActionStep

theorem exactProfiling (op : ProfOp) : InScope op.run := by
  cases op
  case speOnIsb pc =>
    rw [ProfOp.run_speOnIsb]
    profilingActionStep
  all_goals unfold ProfOp.run; profilingActionStep

theorem exactBarrier (b : Barrier) : InScope (Call.barrier b).run := by
  unfold Call.run PreSail.sail_barrier
  profilingActionStep

theorem exactBarrierExt (b : Barrier) : InScope (Call.barrierExt b).run := by
  unfold Call.run PreSail.sail_barrier_ext
  profilingActionStep


end
end IsaWitness.Std.UserView.ConcreteProfilingActionAgreement
