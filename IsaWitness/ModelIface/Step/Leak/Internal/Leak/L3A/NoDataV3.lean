/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveDataEvent
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair

@[expose] public noncomputable section

/-! # L6 Lane L3A (M8): `NoDataV3` — V3 event-trace emptiness & transitivity -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak

namespace IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `t`'s event log extends `s`'s event log. -/
def EventsPrefix (s t : State) : Prop :=
  ∃ δ : List Event, AppendsEvents s t δ

/-- No SVE data read/write events occur in the delta from `s` to `t`. -/
def NoSveData (s t : State) : Prop :=
  ∀ e ∈ eventDelta s t, sveDataEvent e = false

theorem dataVATraceV3_nil : dataVATraceV3 [] = [] := rfl

theorem dataVATraceV3_append (a b : List Event) :
    dataVATraceV3 (a ++ b) = dataVATraceV3 a ++ dataVATraceV3 b := by
  simp [dataVATraceV3]

theorem noDataV3_of_events_eq {s t : State} (eq : t.events = s.events) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have happ : AppendsEvents s t [] := by
    unfold AppendsEvents
    rw [eq, List.append_nil]
  have hd : eventDelta s t = [] := eventDelta_of_appends happ
  refine ⟨⟨[], happ⟩, ?_, ?_⟩
  · intro e he; rw [hd] at he; cases he
  · rw [hd]; rfl

theorem noDataV3_refl (s : State) :
    EventsPrefix s s ∧ NoSveData s s ∧ dataVATraceV3 (eventDelta s s) = [] :=
  noDataV3_of_events_eq rfl

theorem noDataV3_trans {s u t : State}
    (h1 : EventsPrefix s u ∧ NoSveData s u ∧ dataVATraceV3 (eventDelta s u) = [])
    (h2 : EventsPrefix u t ∧ NoSveData u t ∧ dataVATraceV3 (eventDelta u t) = []) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨⟨δ1, ha1⟩, hs1, ht1⟩ := h1
  obtain ⟨⟨δ2, ha2⟩, hs2, ht2⟩ := h2
  have ha12 : AppendsEvents s t (δ1 ++ δ2) := ha1.trans ha2
  have hd1 : eventDelta s u = δ1 := eventDelta_of_appends ha1
  have hd2 : eventDelta u t = δ2 := eventDelta_of_appends ha2
  have hd12 : eventDelta s t = δ1 ++ δ2 := eventDelta_of_appends ha12
  refine ⟨⟨δ1 ++ δ2, ha12⟩, ?_, ?_⟩
  · intro e he
    rw [hd12, List.mem_append] at he
    rcases he with h | h
    · exact hs1 e (hd1 ▸ h)
    · exact hs2 e (hd2 ▸ h)
  · rw [hd12, dataVATraceV3_append, ← hd1, ← hd2, ht1, ht2]
    rfl

end IsaWitness.ModelIface.Step.Leak.L3A
