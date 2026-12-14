/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemorySingleWriteAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteMemoryOrdinaryAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.ConcreteMemoryCallGlue
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

#scoped_call_slice ArmFull.Functions.AArch64_UnalignedAccessFaults using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 25 by memory_call_step
#scoped_call_slice ArmFull.Functions.BigEndian using Agreement as
    IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  reusing [IsaWitness.Std.UserView.ConcreteTranslationAgreement.Leaf] inlining
  [ArmFull.Functions.ImpDefBool, ArmFull.Functions.ImpDefInt, ArmFull.Functions.ImpDefBits,
    ArmFull.Functions.__IMPDEF_boolean, ArmFull.Functions.__IMPDEF_integer,
        ArmFull.Functions.__IMPDEF_bits]
  take 25 by memory_call_step

private theorem singleRead (h : ∀ va n acc aligned pair,
    Agreement (AArch64_MemSingle_read__1 va n acc aligned pair))
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (aligned : Bool) :
    Agreement (AArch64_MemSingle_read va n acc aligned) := by
  unfold AArch64_MemSingle_read
  exact mapG closed _ _ (h va n acc aligned false)

private theorem singleWrite (h : ∀ va n acc aligned pair data,
    Agreement (AArch64_MemSingle_set__1 va n acc aligned pair data))
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (aligned : Bool) (data : BitVec (n * 8)) :
    Agreement (AArch64_MemSingle_set va n acc aligned data) := by
  unfold AArch64_MemSingle_set
  exact h va n acc aligned false _

private structure DataActions : Prop where
  read : ∀ va n acc aligned pair, Agreement (AArch64_MemSingle_read__1 va n acc aligned pair)
  write : ∀ va n acc aligned pair data, Agreement
      (AArch64_MemSingle_set__1 va n acc aligned pair data)
  unaligned : ∀ acc va n, Agreement (AArch64_UnalignedAccessFaults acc va n)
  endian : ∀ acc, Agreement (BigEndian acc)

macro "data_call" a:term:max : tactic => `(tactic| repeat'
  first
  | (ev_head AArch64_MemSingle_read__1; exact ($a).read _ _ _ _ _)
  | (ev_head AArch64_MemSingle_set__1; exact ($a).write _ _ _ _ _ _)
  | (ev_head AArch64_MemSingle_read; exact singleRead ($a).read _ _ _ _)
  | (ev_head AArch64_MemSingle_set; exact singleWrite ($a).write _ _ _ _ _)
  | (ev_head AArch64_UnalignedAccessFaults; exact ($a).unaligned _ _ _)
  | (ev_head BigEndian; exact ($a).endian _)
  | rl_heads closed resolving (intro _ _ _; rfl)
  | ev_known_i IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf
  | use_translation_leaf
  | rl_prims closed resolving (intro _ _ _; rfl)
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem pairRead (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair hi : Bool) : Agreement (Mem_read__2 va n acc pair hi) := by
  unfold Mem_read__2
  data_call a

private theorem pairWrite (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair hi : Bool) (data : BitVec (n * 8)) :
    Agreement (Mem_set__2 va n acc pair hi data) := by
  unfold Mem_set__2
  data_call a

private theorem dataRead (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) :
    Agreement (Mem_read va n acc) := by
  unfold Mem_read
  refine closed.bind _ _ (assertG closed _ _) (fun _ => ?_)
  exact mapG closed _ _ (pairRead a va n acc false false)

private theorem dataReadPair (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) : Agreement (Mem_read__1 va n acc pair) := by
  unfold Mem_read__1
  refine closed.bind _ _ (assertG closed _ _) (fun _ => ?_)
  exact mapG closed _ _ (pairRead a va n acc pair false)

private theorem dataWrite (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (data : BitVec (n * 8)) : Agreement (Mem_set va n acc data) := by
  unfold Mem_set
  exact pairWrite a va n acc false false _

private theorem dataWritePair (a : DataActions) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) (data : BitVec (n * 8)) : Agreement (Mem_set__1 va n acc pair data) := by
  unfold Mem_set__1
  exact pairWrite a va n acc pair false _

private theorem dataActions : DataActions where
  read := ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.AArch64_MemSingle_read__1
  write := ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.AArch64_MemSingle_set__1
  unaligned := ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.AArch64_UnalignedAccessFaults
  endian := ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.BigEndian

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_read__2
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair hi : Bool) :
    Agreement (Mem_read__2 va n acc pair hi) :=
  pairRead dataActions va n acc pair hi

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_set__2
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair hi : Bool) (data : BitVec (n * 8)) :
    Agreement (Mem_set__2 va n acc pair hi data) :=
  pairWrite dataActions va n acc pair hi data

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_read
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Agreement (Mem_read va n acc) :=
  dataRead dataActions va n acc

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_read__1
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool) :
    Agreement (Mem_read__1 va n acc pair) :=
  dataReadPair dataActions va n acc pair

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_set
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (data : BitVec (n * 8)) :
    Agreement (Mem_set va n acc data) :=
  dataWrite dataActions va n acc data

theorem _root_.IsaWitness.Std.UserView.ConcreteMemoryCallGlue.Leaf.ArmFull.Functions.Mem_set__1
    (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool) (data : BitVec (n * 8)) :
    Agreement (Mem_set__1 va n acc pair data) :=
  dataWritePair dataActions va n acc pair data


end
end IsaWitness.Std.UserView.ConcreteMemoryOrdinaryAgreement
