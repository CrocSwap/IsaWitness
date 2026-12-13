/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows00Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows06Part11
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg6 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg6
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg6
  systemReadStep

end
end IsaWitness.Std.UserView.ConcreteSystemRead
