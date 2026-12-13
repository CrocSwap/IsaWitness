/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadBoundary06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadBoundary07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadRows07Part11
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg7 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg7
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg7
  systemReadStep

end
end IsaWitness.Std.UserView.ConcreteSystemRead
