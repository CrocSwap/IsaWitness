/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState
public import IsaWitness.Release.Export.UserSplitImageDefs

@[expose] public noncomputable section
open Sail
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Instruction.Lanes.Split
open Base
set_option autoImplicit false

def cleared : State := { initial with regs := start.regs }

def cHigh : Cfg := (cfgAt cleared 0x1000#64).get (by decide +kernel)

end IsaWitness.Release.Instruction.Lanes.Split
