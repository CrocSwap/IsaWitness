/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveAppend

/-! # D369/A23: quiet actions have an empty V3 data trace

An action that leaves the event list unchanged on every path, including errors, has:
- an empty event delta
- an empty V3 (and V2) data trace
- no V3 run bytes
- no SVE data event

`quiet_traceV3` states this for any `SailM` action that preserves `events` in its result state, ok or error. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem eventDelta_of_events_eq {s t : State} (h : t.events = s.events) : eventDelta s t = [] := by
  simp [eventDelta, h]

theorem dataVATraceV3_of_events_eq {s t : State} (h : t.events = s.events) :
    dataVATraceV3 (eventDelta s t) = [] := by
  rw [eventDelta_of_events_eq h]
  have h2 := congrArg List.length (dataVATraceV3_append [] [])
  simp only [List.nil_append, List.length_append] at h2
  exact List.length_eq_zero_iff.mp (by omega)

theorem dataVATraceV2_of_events_eq {s t : State} (h : t.events = s.events) :
    dataVATraceV2 (eventDelta s t) = [] := by
  rw [eventDelta_of_events_eq h]
  have h2 := congrArg List.length (dataVATraceV2_append [] [])
  simp only [List.nil_append, List.length_append] at h2
  exact List.length_eq_zero_iff.mp (by omega)

theorem runBytesV3_of_events_eq {s t : State} (h : t.events = s.events) : runBytesV3 s t = [] := by
  simp [runBytesV3, dataVATraceV3_of_events_eq h, traceBytes]

theorem runBytes_of_events_eq {s t : State} (h : t.events = s.events) : runBytes s t = [] := by
  simp [runBytes, dataVATraceV2_of_events_eq h, traceBytes]

/-- **Quiet action**: on every path, ok or error, empty V3 and V2 traces and no SVE data event. -/
theorem quiet_traceV3 {α : Type} (m : SailM α)
    (quiet : ∀ s, (Kit.Core.ObservationFrame.stateOf (m s)).events = s.events) (s : State) :
    let t := Kit.Core.ObservationFrame.stateOf (m s)
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ dataVATraceV2 (eventDelta s t) = [] ∧
      runBytesV3 s t = [] ∧ NoSveData s t := by
  intro t
  have h := quiet s
  exact ⟨EventsPrefix.of_append (δ := []) (by simp [t, h]), dataVATraceV3_of_events_eq h, dataVATraceV2_of_events_eq h,
    runBytesV3_of_events_eq h, NoSveData.of_events_eq h⟩

end
end IsaWitness.Std.Leak
