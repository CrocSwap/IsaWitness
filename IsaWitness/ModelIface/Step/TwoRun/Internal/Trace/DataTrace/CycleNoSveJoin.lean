/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveAppend
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveBridge

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem cycle_noSve_join {s x d t : State}
    (pre : EventsPrefix s x) (exec : EventsPrefix x d) (post : EventsPrefix d t)
    (ns : NoSveData s x) (nx : NoSveData x d) (nd : NoSveData d t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  have clean := NoSveData.append (pre.trans exec) post (NoSveData.append pre exec ns nx) nd
  exact ⟨(pre.trans exec).trans post, clean, runBytesV3_eq clean⟩

theorem cycle_noSve_eventsV2 {s x d t : State}
    (pre : EventsPrefix s x) (exec : EventsPrefix x d) (post : EventsPrefix d t)
    (ns : NoSveDataEventsV2 (eventDelta s x)) (nx : NoSveDataEventsV2 (eventDelta x d))
    (nd : NoSveDataEventsV2 (eventDelta d t)) :
    EventsPrefix s t ∧ NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨p, n, b⟩ := cycle_noSve_join pre exec post (noSveDataEventsV2_iff.mp ns)
    (noSveDataEventsV2_iff.mp nx) (noSveDataEventsV2_iff.mp nd)
  exact ⟨p, noSveDataEventsV2_iff.mpr n, b⟩
end IsaWitness.Std.Cycle.Proof
