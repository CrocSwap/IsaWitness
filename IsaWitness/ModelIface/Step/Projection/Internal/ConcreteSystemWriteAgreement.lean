/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetComplete
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTable07
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
  systemWriteStep

theorem runAgreement (op0 op1 crn crm op2 t : Int) :
    ActionRequires (reads IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
        (AArch64_SysRegWrite op0 op1 crn crm op2 t) :=
      by
  apply toRequires
  unfold AArch64_SysRegWrite
  repeat' first
  | (ev_head TakeReset; exact exactWarmReset)
  | scoped_system_step ConcreteSystemWriteScope.direct
      leaf IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf member system_write_member


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
