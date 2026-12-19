/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.UserEntryEvents

/-! # User L2 (A23) A taken pending interrupt and its synchronous end add no V3 data. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A
namespace IsaWitness.Release.Export.UserEntry
set_option autoImplicit false

public theorem irqEndQuiet [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]
    {s u t : State} {req : InterruptReq} {ex : exception}
    (ready : CycleExecReady s) (config : CycleInterruptEntryConfig s.regs)
    (taken : TakePendingInterrupts req s = .error (.User ex) u)
    (finish : SyncEnd u t) (ep : StepInt.CycleEpilogueReady u) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_trans
    (IsaWitness.ModelIface.Step.Cycle.L4.takePending_noDataV3 ready config taken)
    (IsaWitness.ModelIface.Step.Cycle.L3A.syncEnd_noDataV3 finish ep)

end IsaWitness.Release.Export.UserEntry
