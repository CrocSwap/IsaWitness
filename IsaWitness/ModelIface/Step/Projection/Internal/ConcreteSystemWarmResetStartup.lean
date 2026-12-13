/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetSource
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemFeatureReset
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetEntry0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetEntry1
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarmResetEntry2
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm32Slice00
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

theorem warmResetStartup_agreement (tail : SailM Unit) (next : InScope tail) :
    InScope (warmResetStartup tail) := by
  rw [warmResetStartup_eq]
  systemWriteStep
end
end IsaWitness.Std.UserView.ConcreteSystemWrite
