/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV2
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem EventsPrefix.refl (s : State) : EventsPrefix s s :=
  ⟨[], by simp⟩

theorem EventsPrefix.of_append {s t : State} {δ : List Event} (h : t.events.toList = s.events.toList
  ++ δ) : EventsPrefix s t :=
  ⟨δ, h⟩

theorem EventsPrefix.of_eq {s t : State} (h : t.events = s.events) : EventsPrefix s t :=
  ⟨[], by rw [h, List.append_nil]⟩

theorem EventsPrefix.trans {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    EventsPrefix s t := by
  rcases h1 with ⟨δ1, h1⟩
  rcases h2 with ⟨δ2, h2⟩
  exact ⟨δ1 ++ δ2, by rw [h2, h1, List.append_assoc]⟩

theorem eventDelta_of_append {s t : State} {δ : List Event}
    (h : t.events.toList = s.events.toList ++ δ) :
    eventDelta s t = δ := by
  unfold eventDelta
  rw [Array.toList_extract]
  rw [h]
  have hsz : s.events.size = s.events.toList.length := rfl
  have htsz : t.events.size = (s.events.toList ++ δ).length := by
    rw [← Array.length_toList, h]
  rw [htsz, hsz, List.extract_eq_take_drop, List.drop_left, List.length_append,
    Nat.add_sub_cancel_left]
  exact List.take_length

theorem EventsPrefix.eventDelta_append {s m t : State}
    (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    eventDelta s t = eventDelta s m ++ eventDelta m t := by
  rcases h1 with ⟨δ1, h1⟩
  rcases h2 with ⟨δ2, h2⟩
  have h12 : t.events.toList = s.events.toList ++ (δ1 ++ δ2) := by
    rw [h2, h1, List.append_assoc]
  rw [eventDelta_of_append h12, eventDelta_of_append h1, eventDelta_of_append h2]

end IsaWitness.Std.Leak
