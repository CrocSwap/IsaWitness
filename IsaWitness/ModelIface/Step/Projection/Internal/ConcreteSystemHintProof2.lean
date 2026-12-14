/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAuxTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemHintProof1

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.UserView.ConcreteSystemAux IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcreteSystemAux
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_slice ArmFull.Functions.execute_aarch64_instrs_system_hints using InScope
  as IsaWitness.Std.UserView.ConcreteSystemAux.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteSystemAgreement.Leaf,
           IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
               IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.HasArchVersion]
  take 24 by systemAuxStep
end
