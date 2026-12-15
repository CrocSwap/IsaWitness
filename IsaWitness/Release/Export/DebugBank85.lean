/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6DebugRegisters
public import IsaWitness.Cycle.Interface.Vocab
import IsaWitness.Release.Export.SveV1.Step

public section
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Release.Export
set_option autoImplicit false

/-- Profiling and branch-record queries follow from the current user mode and software controls. -/
theorem debugBank85 {s : State} (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) (sw : KernelMaintainedCfg s.regs) :
    Debug.Answers (StatisticalProfilingEnabled ()) s false ∧
    Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false := by
  haveI := SveV1.stepSupplier
  exact ⟨ModelIface.Step.Export.L6DebugRegisters.speOff_of_regs user ns sw,
    ModelIface.Step.Export.L6DebugRegisters.brbeOff_of_regs user ns sw⟩

end IsaWitness.Release.Export
end
