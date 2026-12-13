/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemUnallocatedAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

abbrev InScope {α : Type}
    (p : SailM α) := Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct p

macro "systemReadStep" : tactic =>
  `(tactic| repeat' first
  | ev_system_known IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf
      using IsaWitness.Std.UserView.ConcreteSystemReadScope.direct
  | scoped_system_step IsaWitness.Std.UserView.ConcreteSystemReadScope.direct leaf
      IsaWitness.Std.UserView.ConcreteSystemRead.Leaf member system_read_member)


end
end IsaWitness.Std.UserView.ConcreteSystemRead
