/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryAtomicAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

#scoped_call_slice ArmFull.Functions.MemLoad64B using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.MemLoad64B (va : BitVec 64) (acc : AccessDescriptor) :
    Agreement (MemLoad64B va acc) := by
  unfold _root_.ArmFull.Functions.MemLoad64B
  memory_call_step


#scoped_call_slice ArmFull.Functions.MemStore64B using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.MemStore64B (va : BitVec 64) (data : BitVec 512)
    (acc : AccessDescriptor) :
    Agreement (MemStore64B va data acc) := by
  unfold _root_.ArmFull.Functions.MemStore64B
  memory_call_step


#scoped_call_slice ArmFull.Functions.MemStore64BWithRet using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.MemStore64BWithRet (va : BitVec 64) (data : BitVec 512)
    (acc : AccessDescriptor) :
    Agreement (MemStore64BWithRet va data acc) := by
  unfold _root_.ArmFull.Functions.MemStore64BWithRet
  memory_call_step


end
end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
