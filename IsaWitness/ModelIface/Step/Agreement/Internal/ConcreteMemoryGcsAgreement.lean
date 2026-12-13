/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryLS64Agreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryCallGlue

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

#scoped_call_slice ArmFull.Functions.AddGCSRecord using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.AddGCSRecord (va : BitVec 64) :
    Agreement (AddGCSRecord va) := by
  unfold _root_.ArmFull.Functions.AddGCSRecord
  memory_call_step


#scoped_call_slice ArmFull.Functions.LoadCheckGCSRecord using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 36 callees_only by memory_call_step

theorem Leaf.ArmFull.Functions.LoadCheckGCSRecord (va : BitVec 64) (kind : GCSInstruction) :
    Agreement (LoadCheckGCSRecord va kind) := by
  unfold _root_.ArmFull.Functions.LoadCheckGCSRecord
  memory_call_step


end
end IsaWitness.Std.UserView.ConcreteMemoryCallGlue
