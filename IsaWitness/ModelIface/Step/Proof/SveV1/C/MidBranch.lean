/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.Cycle.Interface.SveV1.C
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private def branchBit (s : State) := s.regs.__BranchTaken
source_projection_frame speBranchBit : SPEPreExecution () using branchBit
source_projection_frame condBranchBit : __DefaultCond .__A64 using branchBit

theorem midNotBranched [IsaWitness.ModelIface.Step.StepFacts]
    {s x : State} {w : BitVec 32}
    (mid : userMid .__A64 w s = .ok () x) : x.regs.__BranchTaken = false := by
  unfold userMid at mid
  obtain ⟨_, _, _, afterEmulator⟩ := IsaWitness.Std.UserView.bind_ok mid
  obtain ⟨_, _, _, afterPmu⟩ := IsaWitness.Std.UserView.bind_ok afterEmulator
  obtain ⟨_, _, branch, afterBranch⟩ := IsaWitness.Std.UserView.bind_ok afterPmu
  obtain ⟨_, a, monitor, afterMonitor⟩ := IsaWitness.Std.UserView.bind_ok afterBranch
  obtain ⟨_, b, cond, afterCondition⟩ := IsaWitness.Std.UserView.bind_ok afterMonitor
  obtain ⟨_, y, details, spe⟩ := IsaWitness.Std.UserView.bind_ok afterCondition
  have suffix := speBranchBit y
  rw [spe] at suffix
  have frame := condBranchBit a
  rw [cond] at frame
  have clear : branchBit a = false := by
    simp only [writeReg, PreSail.writeReg] at branch monitor
    cases branch
    cases monitor
    rfl
  have held : branchBit y = branchBit b := by
    simp only [__SetThisInstrDetails, bind, EStateM.bind, writeReg] at details
    cases details
    rfl
  exact suffix.trans (held.trans (frame.trans clear))

end IsaWitness.Std.SveV1
