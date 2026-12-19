/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Cycle.Export.InstructionData.EpilogueConditions

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Exception
namespace IsaWitness.Release.Instruction.Lanes
set_option autoImplicit false

def DataEntry (u t : State) : Prop :=
  ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry : State),
    (el = 1#2 ∨ el = 2#2) ∧ rec.exceptype = .Exception_DataAbort ∧
    entry.regs = u.regs ∧ t.regs.PSTATE.EL = el ∧
    Iesb.Receipt Iesb.entrySub el rec u.regs._PC 0 entry t

def ReadTerminal (u t : State) : Prop :=
  CycleEpilogueReady t ∧ projRegs t = projRegs u ∧ DataEntry u t

end IsaWitness.Release.Instruction.Lanes
