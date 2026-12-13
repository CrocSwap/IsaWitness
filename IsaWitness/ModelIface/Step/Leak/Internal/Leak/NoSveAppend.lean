/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/A46: `NoSveData` on appended prefixes

Over `s → m → t` with both legs event-log prefixes, the whole delta is the two deltas appended. So
    the whole run
has no SVE data event iff both subpaths have none. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem noSveData_append_iff {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    NoSveData s t ↔ NoSveData s m ∧ NoSveData m t := by
  unfold NoSveData
  rw [h1.eventDelta_append h2]
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem NoSveData.append {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t)
    (n1 : NoSveData s m) (n2 : NoSveData m t) : NoSveData s t :=
  (noSveData_append_iff h1 h2).2 ⟨n1, n2⟩

theorem NoSveData.left {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t)
    (n : NoSveData s t) : NoSveData s m :=
  ((noSveData_append_iff h1 h2).1 n).1

theorem NoSveData.right {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t)
    (n : NoSveData s t) : NoSveData m t :=
  ((noSveData_append_iff h1 h2).1 n).2

/-- The event log of `t` equals that of `s`: no SVE data event. -/
theorem NoSveData.of_events_eq {s t : State} (h : t.events = s.events) : NoSveData s t := by
  intro e he
  simp [eventDelta, h] at he

end

end IsaWitness.Std.Leak
