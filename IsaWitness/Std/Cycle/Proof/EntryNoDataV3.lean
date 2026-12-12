/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SyncEndNoDataV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3Compat
public import IsaWitness.Std.Arch.Exception.Defs.Drive
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.Arch.Exception.Defs.Drive

/-!
# Exception entry adds no V3 data (queue row A46 EntryNoDataV3, burn-5)

* `takeException_noDataV3`: an actual `AArch64_TakeException` run keeps the event log (`takeException_events`), so it
  adds no event, no SVE data event and no V3 data access.
* `entry_noDataV3`: the same from a call state routed to the entry by `Drive.Same` (which keeps the events).
* `entrySyncEnd_noDataV3`: the entry followed by the synchronous end (`syncEnd_noDataV3`).
* `noDataV3_trans`: the three facts compose.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The three no-data facts compose along a prefix chain. -/
theorem noDataV3_trans {s u t : State}
    (h1 : EventsPrefix s u ∧ NoSveData s u ∧ dataVATraceV3 (eventDelta s u) = [])
    (h2 : EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = []) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have hd := EventsPrefix.eventDelta_append h1.1 h2.1
  refine ⟨h1.1.trans h2.1, ?_, ?_⟩
  · intro e he
    rw [hd, List.mem_append] at he
    rcases he with he | he
    · exact h1.2.1 e he
    · exact h2.2.1 e he
  · rw [hd, dataVATraceV3_append, h1.2.2, h2.2.2]; rfl

theorem takeException_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {s t : State} (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) {e : exception}
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (takeException_events el rec ret off s t hc hq e h)

/-- From a call state `u` routed to the entry state `before` with `Drive.Same`. -/
theorem entry_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {u before t : State} (same : Drive.Same u before) (hc : Iesb.EntryCtx el before) (hq : CatchQuiet before)
    {e : exception} (h : AArch64_TakeException el rec ret off before = .error (.User e) t) :
    EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] :=
  noDataV3_trans (noDataV3_of_events_eq same.2.2.2) (takeException_noDataV3 hc hq h)

/-- The entry, then the synchronous end. -/
theorem entrySyncEnd_noDataV3 {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {u before tE t : State} (same : Drive.Same u before) (hc : Iesb.EntryCtx el before) (hq : CatchQuiet before)
    {e : exception} (h : AArch64_TakeException el rec ret off before = .error (.User e) tE)
    (hEnd : SyncEnd tE t) (ready : CycleEpilogueReady tE) :
    EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = [] :=
  noDataV3_trans (entry_noDataV3 same hc hq h) (syncEnd_noDataV3 hEnd ready)

end

end IsaWitness.Std.Cycle.Proof
