/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcretePStateActionAgreement
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
public section

@[expose] def direct : List Loc :=
  [.bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3, .field ._ZA]

abbrev InScope {α : Type} (p : SailM α) := Agreement direct p

macro "pstateActionStep" : tactic =>
  `(tactic| repeat' scoped_system_step direct leaf
    IsaWitness.Std.UserView.ConcretePStateActionAgreement.Leaf member (exact directIn (by decide)))

end
end IsaWitness.Std.UserView.ConcretePStateActionAgreement

open IsaWitness.Std.UserView.ConcretePStateActionAgreement
    IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure

open IsaWitness.Std.UserView.ConcretePStateActionAgreement
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
public section

#scoped_call_slice ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr using InScope
  as IsaWitness.Std.UserView.ConcretePStateActionAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteSystemAgreement.Leaf,
           IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf,
               IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits,
    ArmFull.Functions.HasArchVersion]
  take 24 by pstateActionStep
end
