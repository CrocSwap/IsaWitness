/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.CycleExecuteFrames
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false

def midFlags (s : State) : State :=
  W Register.__ExclusiveMonitorSet false (W Register.__BranchTaken false s)

def recordInstr (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (cond : BitVec 4) : State :=
  W Register.__currentCond cond (W Register.__ThisInstr opcode (W Register.__ThisInstrEnc enc s))

end IsaWitness.Std.UserView.CycleExecuteFrames
