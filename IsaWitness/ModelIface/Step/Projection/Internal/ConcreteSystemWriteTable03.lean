/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part11
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part12
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part13
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part14
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part15
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part16
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part17
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part18
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part19
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part20
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part21
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part22
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows03Part23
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
