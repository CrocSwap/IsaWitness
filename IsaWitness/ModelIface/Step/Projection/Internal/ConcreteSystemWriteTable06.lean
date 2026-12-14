/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part11
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part12
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part13
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part14
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part15
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part16
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part17
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part18
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part19
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part20
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part21
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part22
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows06Part23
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
