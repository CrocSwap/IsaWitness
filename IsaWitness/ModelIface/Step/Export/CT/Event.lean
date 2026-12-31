/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Interface.CT.Event
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak
namespace IsaWitness.Std.CT
set_option autoImplicit false

theorem positions (es : List Event) : (es.map slot).length = es.length :=
  List.length_map slot

theorem Cut.delta [IsaWitness.ModelIface.Step.StepFacts]
    {s t : State} {es : List Event} (h : Cut s t es) :
    eventDelta s t = es :=
  eventDelta_of_appends h.1

theorem Cut.trans [IsaWitness.ModelIface.Step.StepFacts]
    {s t u : State} {es fs : List Event} (h : Cut s t es) (k : Cut t u fs) :
    Cut s u (es ++ fs) := by
  refine ⟨AppendsEvents.trans h.1 k.1, ?_⟩
  rw [Covered, List.map_append, List.mem_append]
  exact fun hx => hx.elim h.2 k.2

private theorem slot_ok {e : Event} (h : slot e ≠ none) :
    slot e = some (eraseValue e) := by
  cases e with
  | memRead _ _ _ k _ =>
    cases k with
    | AK_arch a => cases a <;> first | rfl | exact (h rfl).elim
    | _ => first | rfl | exact (h rfl).elim
  | memWrite _ _ _ k _ _ => cases k <;> first | rfl | exact (h rfl).elim
  | _ => first | rfl | exact (h rfl).elim

theorem Covered.erase {es : List Event} (h : Covered es) :
    es.map slot = (es.map eraseValue).map some := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Covered, List.map_cons, List.mem_cons, not_or] at h
    rw [List.map_cons, List.map_cons, List.map_cons, slot_ok (Ne.symm h.1), ih h.2]

theorem Cut.observer [IsaWitness.ModelIface.Step.StepFacts]
    {s t : State} {es : List Event} (h : Cut s t es) :
    (s.regs._PC, es.map slot) =
      ((cycleLeak s t).1, (cycleLeak s t).2.map some) := by
  rw [cycleLeak, h.delta, h.2.erase]

private theorem one {e : Event} (h : slot e ≠ none) :
    dataVATraceV3 [e] =
      ([e].filterMap explicitRead).map (fun x => (x.2.1, x.2.2, false)) := by
  cases e with
  | memRead _ _ _ k _ =>
    cases k with
    | AK_arch a => cases a <;> first | exact (h rfl).elim | rfl
    | _ => first | exact (h rfl).elim | rfl
  | memWrite _ _ _ k _ _ => cases k <;> first | exact (h rfl).elim | rfl
  | _ => first | exact (h rfl).elim | rfl

theorem Covered.data {es : List Event} (h : Covered es) :
    dataVATraceV3 es = (es.filterMap explicitRead).map (fun x => (x.2.1, x.2.2, false)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Covered, List.map_cons, List.mem_cons, not_or] at h
    change dataVATraceV3 ([e] ++ es) = (([e] ++ es).filterMap explicitRead).map _
    have app : dataVATraceV3 ([e] ++ es) = dataVATraceV3 [e] ++ dataVATraceV3 es :=
      List.filterMap_append
    rw [app, one (Ne.symm h.1), ih h.2, List.filterMap_append, List.map_append]

end IsaWitness.Std.CT
