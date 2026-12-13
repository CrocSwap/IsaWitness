/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Loop.WalkLoopLaws.Defs
import IsaWitness.ModelIface.Arch.Translate.Loop.WalkLoopLaws.Defs
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.WalkLoopBodies
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Loop.WalkLoopLaws
open IsaWitness.Std.Translate.Loop.WalkLoopBodies
set_option autoImplicit false
set_option maxHeartbeats 100000
theorem s1_retry_eq (params : S1TTWParams) (va : BitVec 64) (regime : Regime) (acc :
    AccessDescriptor) (N : Nat) (desc : FullAddress) (address : AddressDescriptor) (walk : TTWState)
    (aligned : Bool) (fuel : Nat) (initial : S1Retry N) :
    (sailUntilFuelM fuel (s1_loop0_condition N) initial (s1_loop0_body params va regime acc N desc
        address walk aligned) : SailME (Result N) (S1Retry N)) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM (S1Retry N)) : SailME (Result N) (S1Retry N))
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration (s1_loop0_body params va regime acc N
            desc address walk aligned) (s1_loop0_condition N)) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel (s1_loop0_condition N) initial (s1_loop0_body
      params va regime acc N desc address walk aligned)

theorem s1_table_eq (params : S1TTWParams) (va : BitVec 64) (regime : Regime) (acc :
    AccessDescriptor) (N : Nat) (walk : TTWState) (fuel : Nat) (initial : S1Table N) :
    (sailUntilFuelM fuel (s1_loop1_condition N) initial (s1_loop1_body params va regime acc N walk)
        : SailME (Result N) (S1Table N)) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM (S1Table N)) : SailME (Result N) (S1Table N))
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration (s1_loop1_body params va regime acc N
            walk) (s1_loop1_condition N)) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel (s1_loop1_condition N) initial (s1_loop1_body
      params va regime acc N walk)

theorem s2_retry_eq (ipa : AddressDescriptor) (params : S2TTWParams) (acc : AccessDescriptor)
    (s1level : Option Int) (N : Nat) (desc : FullAddress) (address : AddressDescriptor) (walk :
    TTWState) (vmid : BitVec 16) (fuel : Nat) (initial : S2Retry N) :
    (sailUntilFuelM fuel (s2_loop0_condition N) initial (s2_loop0_body ipa params acc s1level N desc
        address walk vmid) : SailME (Result N) (S2Retry N)) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM (S2Retry N)) : SailME (Result N) (S2Retry N))
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration (s2_loop0_body ipa params acc s1level N
            desc address walk vmid) (s2_loop0_condition N)) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel (s2_loop0_condition N) initial (s2_loop0_body ipa
      params acc s1level N desc address walk vmid)

theorem s2_table_eq (ipa : AddressDescriptor) (params : S2TTWParams) (acc : AccessDescriptor)
    (s1level : Option Int) (N : Nat) (walkaccess : AccessDescriptor) (fuel : Nat) (initial : S2Table
    N) :
    (sailUntilFuelM fuel (s2_loop1_condition N) initial (s2_loop1_body ipa params acc s1level N
        walkaccess) : SailME (Result N) (S2Table N)) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM (S2Table N)) : SailME (Result N) (S2Table N))
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration (s2_loop1_body ipa params acc s1level N
            walkaccess) (s2_loop1_condition N)) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel (s2_loop1_condition N) initial (s2_loop1_body ipa
      params acc s1level N walkaccess)

theorem s1_retry_condition_eq (N : Nat) (initial : S1Retry N) (state : SequentialState Regs
    oracleChoiceSource) :
    s1_loop0_condition N initial state =
      (let (aligned, descaddress, descriptor, desctype, fault, new_descriptor, s1aarch64, s2fault,
          skl, walkstate) := initial
       .ok (.ok (new_descriptor == descriptor)) state) := by
  rcases initial with ⟨aligned, descaddress, descriptor, desctype, fault, new_descriptor, s1aarch64,
      s2fault, skl, walkstate⟩
  rfl

theorem s1_table_condition_eq (N : Nat) (initial : S1Table N) (state : SequentialState Regs
    oracleChoiceSource) :
    s1_loop1_condition N initial state =
      (let (aligned, descaddress, descriptor, desctype, fault, s1aarch64, s2fs1mro, skl,
          walkaddress, walkstate) := initial
       .ok (.ok (BEq.beq desctype DescriptorType.DescriptorType_Leaf)) state) := by
  rcases initial with ⟨aligned, descaddress, descriptor, desctype, fault, s1aarch64, s2fs1mro, skl,
      walkaddress, walkstate⟩
  rfl

theorem s2_retry_condition_eq (N : Nat) (initial : S2Retry N) (state : SequentialState Regs
    oracleChoiceSource) :
    s2_loop0_condition N initial state =
      (let (descaddress, descriptor, desctype, fault, new_descriptor, skl, walkstate) := initial
       .ok (.ok (new_descriptor == descriptor)) state) := by
  rcases initial with ⟨descaddress, descriptor, desctype, fault, new_descriptor, skl, walkstate⟩
  rfl

theorem s2_table_condition_eq (N : Nat) (initial : S2Table N) (state : SequentialState Regs
    oracleChoiceSource) :
    s2_loop1_condition N initial state =
      (let (descaddress, descriptor, desctype, fault, skl, walkaddress, walkstate) := initial
       .ok (.ok (BEq.beq desctype DescriptorType.DescriptorType_Leaf)) state) := by
  rcases initial with ⟨descaddress, descriptor, desctype, fault, skl, walkaddress, walkstate⟩
  rfl

theorem s1_stage_eq (regime : Regime) (va : BitVec 64) (aligned : Bool) (acc : AccessDescriptor)
    (params : S1TTWParams) (minTx maxTx : Int) (fuel : Nat) (initial : S1Stage) :
    (sailUntilFuelM fuel IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition initial
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body regime va aligned acc params
        minTx maxTx) : SailME (FaultRecord × AddressDescriptor) S1Stage) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM S1Stage) : SailME (FaultRecord × AddressDescriptor)
            S1Stage)
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration
            (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body
                regime va aligned acc params minTx maxTx)
            IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel
      IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition initial
      (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_body regime va aligned acc params
      minTx maxTx)

theorem s1_stage_condition_eq (initial : S1Stage) (state : SequentialState Regs oracleChoiceSource)
    :
    IsaWitness.Std.Translate.Loop.StageLoopBodies.s1_loop0_condition initial state =
      (let (descaccess, descaddress, descriptor, fault, mem_desc, new_desc, s1aarch64, s2aligned,
          walkstate) := initial
       .ok (.ok ((new_desc == descriptor) || (mem_desc == new_desc))) state) := by
  rcases initial with ⟨descaccess, descaddress, descriptor, fault, mem_desc, new_desc, s1aarch64,
      s2aligned, walkstate⟩
  rfl

theorem s2_stage_eq (ipa : AddressDescriptor) (s1level : Option Int) (aligned : Bool) (acc :
    AccessDescriptor) (params : S2TTWParams) (minTx maxTx : Int) (fuel : Nat) (initial : S2Stage) :
    (sailUntilFuelM fuel IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_condition initial
        (IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_body ipa s1level aligned acc params
        minTx maxTx) : SailME (FaultRecord × AddressDescriptor) S2Stage) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM S2Stage) : SailME (FaultRecord × AddressDescriptor)
            S2Stage)
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration
            (IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_body
                ipa s1level aligned acc params minTx maxTx)
            IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_condition) initial :=
  IsaWitness.Std.Kit.Core.FuelLoops.until_eq fuel
      IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_condition initial
      (IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_body ipa s1level aligned acc params
      minTx maxTx)

theorem s2_stage_condition_eq (initial : S2Stage) (state : SequentialState Regs oracleChoiceSource)
    :
    IsaWitness.Std.Translate.Loop.StageLoopBodies.s2_loop0_condition initial state =
      (let (descaddress, descriptor, fault, mem_desc, new_desc, s2fs1mro, walkstate) := initial
       .ok (.ok ((new_desc == descriptor) || (mem_desc == new_desc))) state) := by
  rcases initial with ⟨descaddress, descriptor, fault, mem_desc, new_desc, s2fs1mro, walkstate⟩
  rfl
end IsaWitness.Std.Translate.Loop.WalkLoopLaws
