/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part11
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part12
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part13
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part14
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part15
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part16
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part17
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part18
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part19
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part20
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part21
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part22
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows00Part23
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
