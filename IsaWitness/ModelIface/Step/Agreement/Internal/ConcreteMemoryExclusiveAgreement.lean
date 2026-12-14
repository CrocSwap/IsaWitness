/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryOrdinaryAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

#scoped_call_slice ArmFull.Functions.AArch64_SetExclusiveMonitors using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.AArch64_SetExclusiveMonitors (va : BitVec 64) (size : Int) :
    Agreement (AArch64_SetExclusiveMonitors va size) := by
  unfold _root_.ArmFull.Functions.AArch64_SetExclusiveMonitors
  memory_call_step


#scoped_call_slice ArmFull.Functions.AArch64_ExclusiveMonitorsPass using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.AArch64_ExclusiveMonitorsPass (va : BitVec 64) (size : Int) :
    Agreement (AArch64_ExclusiveMonitorsPass va size) := by
  unfold _root_.ArmFull.Functions.AArch64_ExclusiveMonitorsPass
  memory_call_step


end
end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
