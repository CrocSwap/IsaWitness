/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcretePacAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcretePacAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxHeartbeats 2500000
set_option autoImplicit false
public section

#scoped_call_slice ArmFull.Functions.AuthIB using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AuthDA using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AuthDB using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AddPACIA using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AddPACIB using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AddPACDA using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AddPACDB using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.AddPACGA using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

#scoped_call_slice ArmFull.Functions.Strip using Agreement as
    IsaWitness.Std.UserView.ConcretePacAgreement.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_bits] take 55 by pac_step

theorem exactPAC (op : PacOp) : Agreement op.run := by
  cases op with
  | add key p m => cases key <;> unfold PacOp.run <;> pac_step
  | auth key p m c => cases key <;> unfold PacOp.run <;> pac_step
  | addGeneric x y => unfold PacOp.run; pac_step
  | strip p d => unfold PacOp.run; pac_step
end
end IsaWitness.Std.UserView.ConcretePacAgreement
