/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0194
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.DebugOff

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.DebugOff
set_option autoImplicit false

theorem brbeOff_of_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.NonSecureCycle s.regs →
          IsaWitness.Std.Cycle.KernelMaintainedCfg s.regs →
            IsaWitness.Std.Debug.Answers (ArmFull.Functions.BranchRecordAllowed s.regs.PSTATE.EL) s
              Bool.false :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.brbeOff_of_regs

theorem speOff_of_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.NonSecureCycle s.regs →
          IsaWitness.Std.Cycle.KernelMaintainedCfg s.regs →
            IsaWitness.Std.Debug.Answers (ArmFull.Functions.StatisticalProfilingEnabled Unit.unit)
              s Bool.false :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.speOff_of_regs

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.DebugOff
