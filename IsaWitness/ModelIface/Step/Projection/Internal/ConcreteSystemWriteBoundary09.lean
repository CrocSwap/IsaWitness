/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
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

theorem Leaf.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4 :
    prop_stmt% @_root_.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.SVCR_SysRegWrite_6af153139ced98f4
  systemWriteStep


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
