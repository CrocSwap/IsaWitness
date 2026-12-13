/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64Slice22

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
  take 10 by systemWriteStep

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg0
    :
    prop_stmt% @_root_.ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg0 (@InScope) := by
  intros
  unfold _root_.ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg0
  systemWriteStep

#scoped_call_slice ArmFull.Functions.AArch32_AutoGen_ArchitectureReset using InScope
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf reusing [] inlining [] take 1 by
  systemWriteStep
end
