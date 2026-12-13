/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTable09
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegRead :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead
  systemReadStep

theorem runAgreement (op0 op1 crn crm op2 t : Int) :
    ActionRequires (reads IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
        (AArch64_SysRegRead op0 op1 crn crm op2 t) :=
      by
  apply toRequires
  unfold AArch64_SysRegRead
  systemReadStep


end
end IsaWitness.Std.UserView.ConcreteSystemRead
