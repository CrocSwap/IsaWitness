/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.CycleWalkEventsBase.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEventsBase

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleWalkEventsBase
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem occLabel_events :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (site : Nat),
      @IsaWitness.Std.Kit.Core.ObservationFrame.Preserves (Sail.Error ArmFull.exception)
        IsaWitness.Std.State Sail.ConcurrencyInterfaceV1.ChoiceLabel
        (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
        IsaWitness.Std.Leak.eventsObs
        (@Sail.ConcurrencyInterfaceV1.PreSail.occLabel ArmFull.Regs ArmFull.instArch_armFull
          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.exception site) :=
  @_root_.IsaWitness.Std.Leak.occLabel_events

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleWalkEventsBase
