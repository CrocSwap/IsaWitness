/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemorySingleReadAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

#scoped_call_slice ArmFull.Functions.AArch64_MemSingle_set__1 using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 30 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.AArch64_MemSingle_set__1
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (aligned pair : Bool)
        (data : BitVec (n * 8)) :
    Agreement (AArch64_MemSingle_set__1 va n acc aligned pair data) := by
  unfold _root_.ArmFull.Functions.AArch64_MemSingle_set__1
  memory_call_step


end
end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
