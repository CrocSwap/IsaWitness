/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemUnallocatedAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWrite128Scope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWrite128
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

abbrev InScope {α : Type}
    (p : SailM α) := Agreement IsaWitness.Std.UserView.ConcreteSystemWrite128Scope.direct p

macro "systemWrite128Step" : tactic =>
  `(tactic| repeat' first
  | ev_system_known IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf
      using IsaWitness.Std.UserView.ConcreteSystemWrite128Scope.direct
  | scoped_system_step IsaWitness.Std.UserView.ConcreteSystemWrite128Scope.direct leaf
      IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf member system_write128_member)


end
end IsaWitness.Std.UserView.ConcreteSystemWrite128
