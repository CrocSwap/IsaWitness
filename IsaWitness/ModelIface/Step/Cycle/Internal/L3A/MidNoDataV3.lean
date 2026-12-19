/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.StepInt
open IsaWitness.Std.Cycle IsaWitness.Std.Leak IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.ModelIface.Step.Leak.L3A

namespace IsaWitness.ModelIface.Step.Cycle.L3A
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable [IsaWitness.ModelIface.Step.StepFacts]

source_success_projection_frame mid_events : fun (enc : __InstrEnc) (w : BitVec 32) =>
    (StepInt.userMid enc w : SailM Unit) using (fun s : State => s.events)

theorem userMid_noDataV3 {s t : State} {enc : __InstrEnc} {w : BitVec 32}
    (h : StepInt.userMid enc w s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (mid_events enc w s () t h)

end IsaWitness.ModelIface.Step.Cycle.L3A
