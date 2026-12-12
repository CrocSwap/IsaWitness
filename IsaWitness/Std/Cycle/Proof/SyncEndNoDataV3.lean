module
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem syncEnd_noDataV3 {s t : State} (h : SyncEnd s t) (ready : CycleEpilogueReady s) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (userEnd_events ((cycleEpilogueReady_iff s).1 ready).1 h.1)

theorem retire_noDataV3 {s m t : State} (step : StepReady s)
    (hp : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s = .ok () m)
    (he : userEnd m = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (retire_events step hp he)

end
end IsaWitness.Std.Cycle.Proof
