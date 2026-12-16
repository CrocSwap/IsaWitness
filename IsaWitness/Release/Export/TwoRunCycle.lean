/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue

/-!
# [X] `Release.Export.TwoRunCycle`: the C6 cycle lift's prologue pairing (D1678)

Piece 1 of the C6 cycle lift. Landed so far: `cycleDraws_spair` (the cycle's request draws pair
from every `SLow S` pair, with equal requests and no events; claim condition `CC-TR-UNKNOWN`,
`Std.TwoRun.OraclePublic`). Single-run form: `ModelIface.Step.Export.TwoRunCycle.cycleDraws_run`.
Not yet: `TakePendingInterrupts`, `resetCheck`, and the user body. Nothing here is a CT0 claim for
the cycle.
-/

public section
namespace IsaWitness.Release.Export.TwoRunCycle
export IsaWitness.Release.TwoRun (cycleDraws_spair)
export IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run)
end IsaWitness.Release.Export.TwoRunCycle
