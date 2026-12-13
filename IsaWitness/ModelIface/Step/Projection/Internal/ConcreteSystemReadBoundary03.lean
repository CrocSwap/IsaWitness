/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTactics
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

theorem Leaf.ArmFull.Functions.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 :
    prop_stmt% @_root_.ArmFull.Functions.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
  systemReadStep


end
end IsaWitness.Std.UserView.ConcreteSystemRead
