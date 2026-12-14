/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrResultTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrResultRows00Part00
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysInstrWithResult :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysInstrWithResult
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrResultScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysInstrWithResult
  systemInstrResultStep

end
end IsaWitness.Std.UserView.ConcreteSystemInstrResult
