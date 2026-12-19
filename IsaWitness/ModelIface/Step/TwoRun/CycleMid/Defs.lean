/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.UserView.CycleExecuteFrames (midFlags)
set_option autoImplicit false

/-- The condition `__DefaultCond enc` returns from `s`. -/
noncomputable def condVal (enc : __InstrEnc) (s : State) : BitVec 4 :=
  match (__DefaultCond enc : SailM (BitVec 4)) s with
  | .ok c _ => c
  | .error _ _ => 0

/-- The public part of `userMid`'s bookkeeping for an A64 word `w`. -/
def midRest (w : BitVec 32) (r : Regs) : Regs :=
  Register.__ThisInstr.set w (Register.__ThisInstrEnc.set .__A64
    (Register.__ExclusiveMonitorSet.set false (Register.__BranchTaken.set false r)))

/-- The footprint of `midRest`. -/
def midRestFp : Footprint :=
  [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
    .bBitVec_32 .__ThisInstr]

/-- The `__currentCond` write. -/
def condSet (c : BitVec 4) (r : Regs) : Regs := Register.__currentCond.set c r

/-- The footprint of `condSet`. -/
def condFp : Footprint := [.bBitVec_4 .__currentCond]

/-- `userMid`'s state before `SPEPreExecution`, from the state after the PMU event. -/
def midState (w : BitVec 32) (u : State) (c : BitVec 4) : State :=
  { u with regs := condSet c (midRest w u.regs), choiceOcc := (bumpState 7631 u).choiceOcc }

/-- The drawn condition of `userMid`, from the state after the PMU event. -/
noncomputable def midCond (u : State) : BitVec 4 := condVal .__A64 (midFlags u)

end IsaWitness.ModelIface.Step.TwoRun
