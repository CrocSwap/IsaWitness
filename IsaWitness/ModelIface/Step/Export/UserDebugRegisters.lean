/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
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
namespace IsaWitness.ModelIface.Step.Export.UserDebugRegisters
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem speOff_of_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.NonSecureCycle
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
          IsaWitness.Std.Cycle.KernelMaintainedCfg
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
            @IsaWitness.Std.Debug.Answers Bool
              (ArmFull.Functions.StatisticalProfilingEnabled Unit.unit) s Bool.false :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.speOff_of_regs

theorem brbeOff_of_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.NonSecureCycle
            (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
          IsaWitness.Std.Cycle.KernelMaintainedCfg
              (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s) →
            @IsaWitness.Std.Debug.Answers Bool
              (ArmFull.Functions.BranchRecordAllowed
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                      s).PSTATE.EL)
              s Bool.false :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.brbeOff_of_regs

end IsaWitness.ModelIface.Step.Export.UserDebugRegisters
