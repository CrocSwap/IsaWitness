/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.Cycle.OutcomeDefs
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

public theorem sve_taken_events {z final : State} (ready : CycleEpilogueReady z)
    (done : userEnd z = .ok () final) :
    EventsPrefix z final ∧ dataVATraceV3 (eventDelta z final) = [] := by
  obtain ⟨pre,_,empty⟩ := noDataV3_of_events_eq
    (userEnd_events ((cycleEpilogueReady_iff z).1 ready).1 done)
  exact ⟨pre,empty⟩

end IsaWitness.Chip.GB10
