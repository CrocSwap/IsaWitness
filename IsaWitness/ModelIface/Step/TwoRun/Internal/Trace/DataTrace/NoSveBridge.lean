/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserDataTraceV2
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std.Cycle.Proof

theorem noSveDataEventsV2_iff {es : List Event} :
    NoSveDataEventsV2 es ↔ ∀ e ∈ es, sveDataEvent e = false := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases e with
  | memRead _ _ _ k _ | memWrite _ _ _ k _ _ =>
    cases k with
    | AK_arch a => cases a <;> simp [sveDataEvent]
    | _ => simp [sveDataEvent]
  | _ => simp [sveDataEvent]

theorem noSveDataEventsV2_trace {s t : State} :
    NoSveDataEventsV2 (eventDelta s t) ↔
      dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t) :=
  noSveDataEventsV2_iff.trans noSveData_iff_traceEq

theorem OrderedCut.toV3_of_noSveDataEventsV2 {s : State}
    {r : EStateM.Result (Sail.Error exception) State Unit} {L ws} (h : OrderedCut s r L ws)
    (hs : NoSveDataEventsV2 (eventDelta s (Kit.Core.ObservationFrame.stateOf r))) :
    OrderedCutV3 s r L ws :=
  h.toV3 (noSveDataEventsV2_iff.mp hs)

end IsaWitness.Std.Leak
