/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L4.EntryNoDataV3
public import IsaWitness.ModelIface.Arch.Interface.UserIrqEvents
public import IsaWitness.Cycle.Interface.CycleStmt

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Leak IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.Leak.L3A

namespace IsaWitness.ModelIface.Step.Cycle.L4
set_option autoImplicit false

theorem takePending_noDataV3 [IsaWitness.ModelIface.Step.StepFacts]
    [irq : IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]
    {s t : State} {req : InterruptReq} {ex : exception}
    (hExec : CycleExecReady s) (hInt : CycleInterruptEntryConfig s.regs)
    (hr : TakePendingInterrupts req s = .error (.User ex) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨entryConfig, noNmi, noTme, ras⟩ := hInt
  exact noDataV3_of_events_eq (irq.takePending_events takeException_events
    hExec.1.user hExec.1.off entryConfig noNmi noTme ras hr)

end IsaWitness.ModelIface.Step.Cycle.L4
