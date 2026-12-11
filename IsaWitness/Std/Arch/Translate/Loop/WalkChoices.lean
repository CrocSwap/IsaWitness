/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Std.Kit.Pilot.Driver
import all Sail.ConcurrencyInterfaceV1
import all ArmFull.SpecializationV1
import all ArmFull.Fn.M0016
import all ArmFull.Fn.M0017
import all ArmFull.Fn.M0019
import all ArmFull.Fn.M0097
import all ArmFull.Fn.M0098
import all ArmFull.Fn.M0144
import all ArmFull.Fn.M0150
import all ArmFull.Fn.M0151
import all ArmFull.Fn.M0166

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Loop.WalkChoices

abbrev State := SequentialState Regs oracleChoiceSource
set_option maxHeartbeats 100000
set_option maxRecDepth 4096

def context_spec_val (label : ChoiceLabel) (before : State) : TLBContext :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_TLBContext label () before)

theorem context_spec (label : ChoiceLabel) (before : State) :
    undefined_TLBContext label () before = .ok (context_spec_val label before) before := by
  with_unfolding_all rfl

def record_spec_val (label : ChoiceLabel) (before : State) : TLBRecord :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_TLBRecord label () before)

theorem record_spec (label : ChoiceLabel) (before : State) :
    undefined_TLBRecord label () before = .ok (record_spec_val label before) before := by
  with_unfolding_all rfl

def address_spec_val (label : ChoiceLabel) (before : State) : AddressDescriptor :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_AddressDescriptor label () before)

theorem address_spec (label : ChoiceLabel) (before : State) :
    undefined_AddressDescriptor label () before = .ok (address_spec_val label before) before := by
  with_unfolding_all rfl

def descriptor_type_spec_val (label : ChoiceLabel) (before : State) : DescriptorType :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_DescriptorType label () before)

theorem descriptor_type_spec (label : ChoiceLabel) (before : State) :
    undefined_DescriptorType label () before = .ok (descriptor_type_spec_val label before) before := by
  with_unfolding_all rfl

end IsaWitness.Std.Translate.Loop.WalkChoices
