/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysReg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysReg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton

/-!
# `CallEventsV1`: non-memory calls with no data bytes (ok path, decision 233)

A barrier logs one barrier event, and an EL0 MRS / MSR of a user register (with the write path ready) logs no event,
so neither has explicit data bytes. The other non-memory kinds (`sys`, `exc`, `profile`, `debug`, `pac`, `query`,
`defect`, `failDsbTransaction`, and `userSys` keyed / `dcZva` / `msrImm` / `hint` / `timedWait`) are not covered here.
-/

namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

private theorem logEvent_bytes (e : Event) (s t : State)
    (h : (PreSail.logEvent e : SailM Unit) s = .ok () t) (he : dataVATraceV2 [e] = []) :
    EventsPrefix s t ∧ runBytes s t = [] := by
  simp only [PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h
  cases h
  have ha : ({ s with events := s.events.push e } : State).events.toList = s.events.toList ++ [e] := by
    simp [Array.toList_push]
  refine ⟨EventsPrefix.of_append ha, ?_⟩
  rw [runBytes, eventDelta_of_append ha, he]
  rfl

private theorem same_events_bytes {s t : State} (h : t.events = s.events) :
    EventsPrefix s t ∧ runBytes s t = [] :=
  ⟨EventsPrefix.of_eq h, by simp [runBytes, eventDelta, h, dataVATraceV2_nil, traceBytes]⟩

@[expose] public section

/-- The non-memory calls covered here, with what each needs. -/
def NonMemV1 : {α : Type} → Call α → Regs → Prop
  | _, .barrier _, _ => True
  | _, .barrierExt _, _ => True
  | _, .userSys (.read _ _), r => SysTable.writeReady r = true
  | _, .userSys (.write _ _), r => SysTable.writeReady r = true
  | _, _, _ => False

end

public section

/-- **Non-memory calls, ok path (CallEventsV1).** A covered non-memory call that returns appends events with no
explicit data bytes. -/
theorem nonMemV1_bytes {α : Type} (c : Call α) (s : State) (hc : NonMemV1 c s.regs) (v : α) (t : State)
    (h : c.run s = .ok v t) : EventsPrefix s t ∧ runBytes s t = [] := by
  cases c with
  | barrier b =>
    exact logEvent_bytes _ s t h (by simp [dataVATraceV2])
  | barrierExt b =>
    exact logEvent_bytes _ s t h (by simp [dataVATraceV2])
  | userSys op =>
    cases op with
    | read r x =>
      exact same_events_bytes (mrs_pair r x hc hc (lowEq_refl (D := fun _ => False) s) h h).1
    | write r x =>
      exact same_events_bytes (msr_pair r x hc hc (lowEq_refl (D := fun _ => False) s) h h).1
    | _ => exact hc.elim
  | _ => exact hc.elim

end

end IsaWitness.Std.Leak
