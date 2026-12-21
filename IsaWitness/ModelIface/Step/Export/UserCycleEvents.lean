/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleStmt
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.MidNoDataV3
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3

public section
namespace IsaWitness.ModelIface.Step.Export.UserCycleEvents
export IsaWitness.ModelIface.Step.Cycle.L3A
  (mid_events userMid_noDataV3 userEnd_events syncEnd_noDataV3 retire_noDataV3)

open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A

theorem midTrace [IsaWitness.ModelIface.Step.StepFacts] {s t : State}
    {enc : __InstrEnc} {w : BitVec 32} (h : StepInt.userMid enc w s = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  IsaWitness.ModelIface.Step.Cycle.L3A.userMid_noDataV3 h

end IsaWitness.ModelIface.Step.Export.UserCycleEvents
end
