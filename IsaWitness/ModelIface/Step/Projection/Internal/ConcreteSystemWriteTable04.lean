/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part11
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part12
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part13
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part14
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part15
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part16
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part17
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part18
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part19
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part20
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part21
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part22
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows04Part23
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
