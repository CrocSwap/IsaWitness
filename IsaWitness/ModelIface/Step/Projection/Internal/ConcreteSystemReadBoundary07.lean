/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadPmsEventFilter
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

theorem Leaf.ArmFull.Functions.PMSNEVFR_EL1_SysRegRead_be9e8b2bf9a915f4 :
    prop_stmt% @_root_.ArmFull.Functions.PMSNEVFR_EL1_SysRegRead_be9e8b2bf9a915f4
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.PMSNEVFR_EL1_SysRegRead_be9e8b2bf9a915f4
  systemReadStep


end
end IsaWitness.Std.UserView.ConcreteSystemRead
