/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAddrTranslateCore2

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.UserView.ConcreteSystemInstr IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcreteSystemInstr
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_slice ArmFull.Functions.AArch64_AT using InScope
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
           IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.HasArchVersion]
  take 22 by systemInstrStep
end
