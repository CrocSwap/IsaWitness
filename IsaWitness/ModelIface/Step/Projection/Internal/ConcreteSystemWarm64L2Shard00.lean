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
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallLayer
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcreteSystemWrite
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_layer ArmFull.Functions.AArch64_TakeReset using InScope
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
           IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.HasArchVersion]
  excluding [ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg0,
    ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg1,
    ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg2,
    ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg3,
    ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg4,
    ArmFull.Functions.AArch64_IMPDEFResets,
    ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg3]
  shard 0 of 2 by systemWriteStep
end
