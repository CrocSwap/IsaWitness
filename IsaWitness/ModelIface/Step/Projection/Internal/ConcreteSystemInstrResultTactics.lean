/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemUnallocatedAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrResultScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemInstrResult
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

abbrev InScope {α : Type}
    (p : SailM α) := Agreement IsaWitness.Std.UserView.ConcreteSystemInstrResultScope.direct p

macro "systemInstrResultStep" : tactic =>
  `(tactic| repeat' first
  | ev_system_known IsaWitness.Std.UserView.ConcreteSystemUnallocatedAgreement.Leaf
      using IsaWitness.Std.UserView.ConcreteSystemInstrResultScope.direct
  | scoped_system_step IsaWitness.Std.UserView.ConcreteSystemInstrResultScope.direct leaf
      IsaWitness.Std.UserView.ConcreteSystemInstrResult.Leaf member system_instrresult_member)


end
end IsaWitness.Std.UserView.ConcreteSystemInstrResult
