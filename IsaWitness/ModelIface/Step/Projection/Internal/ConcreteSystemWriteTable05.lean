/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteBoundary04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part07
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part08
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part09
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part10
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part11
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part12
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part13
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part14
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part15
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part16
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part17
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part18
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part19
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part20
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part21
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part22
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteRows05Part23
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

theorem Leaf.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5 :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
