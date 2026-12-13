/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteTranslationAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open IsaWitness.Std.UserView.ConcreteTranslationAgreement

public section

#scoped_call_slice ArmFull.Functions.AArch64_TranslateAddress
  using Agreement as IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf
  reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.__IMPDEF_bits, ArmFull.Functions.HasArchVersion]
  take 65 by translation_step

end
