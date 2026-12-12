module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.Std.Cycle.Proof.S3CycleEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem noDataV3_of_events_eq {s t : State} (eq : t.events = s.events) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have h : eventDelta s t = [] := eventDelta_of_append (δ := []) (by rw [eq, List.append_nil])
  refine ⟨⟨[], by rw [eq, List.append_nil]⟩, ?_, ?_⟩
  · simp [NoSveData, h]
  · rw [h]; rfl

theorem reachFetch_noDataV3 {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {drawn : __InstrEnc × BitVec 32}
    (h : ReachFetch s t drawn) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (reachFetch_events inv s c acc H h)

theorem userMid_noDataV3 {s t : State} {enc : __InstrEnc} {w : BitVec 32}
    (step : StepReady s) (h : userMid enc w s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (userMid_events s enc w step h)

end
end IsaWitness.Std.Cycle.Proof
