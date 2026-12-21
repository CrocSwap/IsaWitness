/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedAbort.Input
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedAbort.Registers

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Registers
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem regs :
    @Eq.{1} ArmFull.Regs
      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
        IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.pre)
      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
        IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.u) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.MappedAbort.Byte.regs

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedAbort.Registers
