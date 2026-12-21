/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.MidNoDataV3
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3

public section
namespace IsaWitness.ModelIface.Step.Export.UserCycleEvents
export IsaWitness.ModelIface.Step.Cycle.L3A
  (mid_events userMid_noDataV3 userEnd_events syncEnd_noDataV3 retire_noDataV3)
end IsaWitness.ModelIface.Step.Export.UserCycleEvents
end
