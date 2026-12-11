/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Agreement.Internal.ConcreteMemoryAbort32Graph0

open IsaWitness.Std.UserView.ConcreteMemoryCallGlue

public section
#scoped_call_slice ArmFull.Functions.AArch32_Abort using Agreement as IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.__IMPDEF_bits]
  take 33 by memory_call_step
end
