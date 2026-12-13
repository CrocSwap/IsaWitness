/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrResultTable00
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

theorem runAgreement (op0 op1 crn crm op2 t : Int) :
    ActionRequires (reads IsaWitness.Std.UserView.ConcreteSystemInstrResultScope.direct)
        (AArch64_SysInstrWithResult op0 op1 crn crm op2 t) :=
      by
  apply toRequires
  unfold AArch64_SysInstrWithResult
  systemInstrResultStep


end
end IsaWitness.Std.UserView.ConcreteSystemInstrResult
