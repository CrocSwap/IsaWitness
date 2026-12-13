/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
import Sail.ConcurrencyInterfaceV1
import ArmFull.SpecializationV1
import ArmFull.Fn.M0016
import ArmFull.Fn.M0017
import ArmFull.Fn.M0019
import ArmFull.Fn.M0097
import ArmFull.Fn.M0098
import ArmFull.Fn.M0144
import ArmFull.Fn.M0150
import ArmFull.Fn.M0151
import ArmFull.Fn.M0166

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Loop.WalkChoices

omit hMF in
abbrev State := SequentialState Regs oracleChoiceSource
set_option maxHeartbeats 100000
set_option maxRecDepth 4096

omit hMF in
def context_spec_val (label : ChoiceLabel) (before : State) : TLBContext :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_TLBContext label () before)

theorem context_spec (label : ChoiceLabel) (before : State) :
    undefined_TLBContext label () before = .ok (context_spec_val label before) before := by
  with_unfolding_all rfl

omit hMF in
def record_spec_val (label : ChoiceLabel) (before : State) : TLBRecord :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_TLBRecord label () before)

theorem record_spec (label : ChoiceLabel) (before : State) :
    undefined_TLBRecord label () before = .ok (record_spec_val label before) before := by
  with_unfolding_all rfl

omit hMF in
def address_spec_val (label : ChoiceLabel) (before : State) : AddressDescriptor :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_AddressDescriptor label () before)

theorem address_spec (label : ChoiceLabel) (before : State) :
    undefined_AddressDescriptor label () before = .ok (address_spec_val label before) before := by
  with_unfolding_all rfl

omit hMF in
def descriptor_type_spec_val (label : ChoiceLabel) (before : State) : DescriptorType :=
  IsaWitness.Std.Kit.Pilot.Contract.resultValue (undefined_DescriptorType label () before)

theorem descriptor_type_spec (label : ChoiceLabel) (before : State) :
    undefined_DescriptorType label () before = .ok (descriptor_type_spec_val label before) before :=
        by
  with_unfolding_all rfl

end IsaWitness.Std.Translate.Loop.WalkChoices
