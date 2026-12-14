/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L3Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L3Shard01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64A32Seg0Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64A32Seg3Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg0Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg1Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg2Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg3Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Seg4Cut
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64ImpdefFactored

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcreteSystemWrite
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_slice ArmFull.Functions.AArch64_TakeReset using InScope
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
           IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.HasArchVersion]
  take 20 by systemWriteStep
end
