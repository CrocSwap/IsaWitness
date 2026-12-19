/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.Leak.L3A IsaWitness.ModelIface.Step.Cycle.L3A

namespace IsaWitness.ModelIface.Step.Cycle.L4
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem takeException_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {s t : State} (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) {e : exception}
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (takeException_events el rec ret off s t hc hq e h)

/-- From a call state `u` routed to the entry state `before` with `Drive.Same`. -/
theorem entry_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {u before t : State} (same : Drive.Same u before) (hc : Iesb.EntryCtx el before)
    (hq : CatchQuiet before)
    {e : exception} (h : AArch64_TakeException el rec ret off before = .error (.User e) t) :
    EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] :=
  noDataV3_trans (noDataV3_of_events_eq same.2.2.2) (takeException_noDataV3 hc hq h)

/-- The entry, then the synchronous end. -/
theorem entrySyncEnd_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {u before tE t : State} (same : Drive.Same u before) (hc : Iesb.EntryCtx el before)
    (hq : CatchQuiet before)
    {e : exception} (h : AArch64_TakeException el rec ret off before = .error (.User e) tE)
    (hEnd : SyncEnd tE t) (ready : StepInt.CycleEpilogueReady tE) :
    EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] :=
  noDataV3_trans (entry_noDataV3 same hc hq h) (syncEnd_noDataV3 hEnd ready)

end IsaWitness.ModelIface.Step.Cycle.L4
