/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetStartup
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetVariant
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetConfig
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register ArmFull.Feature
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem exactWarmReset : InScope (TakeReset false) := by
  rw [warmResetSource, warmResetCold_inactive]
  apply warmResetStartup_agreement
  refine (closed ConcreteSystemWriteScope.direct).bind _ _ ((closed _).pure ()) (fun _ => ?_)
  exact warmResetVariant_agreement _ warmResetConfig_agreement


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
