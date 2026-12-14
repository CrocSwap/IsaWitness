/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard07
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcreteSystemWrite
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg3
    :
    prop_stmt% @_root_.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg3 (@InScope) := by
  intros
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg3
  systemWriteStep
end
