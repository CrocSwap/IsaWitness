/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0606
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Arch.Interface.UserIrqEvents
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.L4.IrqNoDataV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L4.IrqNoDataV3
set_option autoImplicit false

theorem takePending_noDataV3 :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] [irq : IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]
      {s t : IsaWitness.Std.State} {req : ArmFull.InterruptReq} {ex : ArmFull.exception},
      IsaWitness.Std.UserView.CycleExecReady s →
        IsaWitness.Std.UserView.CycleInterruptEntryConfig s.regs →
          Eq.{1} (ArmFull.Functions.TakePendingInterrupts req s)
              (EStateM.Result.error.{0} (Sail.Error.User ex) t) →
            And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s t)
              (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s t)
                (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                  List.nil.{0})) :=
  @_root_.IsaWitness.ModelIface.Step.Cycle.L4.takePending_noDataV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.L4.IrqNoDataV3
