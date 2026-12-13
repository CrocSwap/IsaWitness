/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Tactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Rows00Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Rows00Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Rows00Part02
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemRead128
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegRead128 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead128
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemRead128Scope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead128
  systemRead128Step

end
end IsaWitness.Std.UserView.ConcreteSystemRead128
