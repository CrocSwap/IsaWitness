/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.NoDataV3
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.FlatLEProps
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.WBMapProps

/-!
# [X] L6 Lane L3A Step-side exports (D1044)

Exports `NoDataV3` (V3 event-trace emptiness & transitivity), `FlatLEProps` (`leStore` /
`leVal_leStore`), and `WBMapProps` (`wbMap_of_cfg`, `wbMap_of_regs`).
-/

namespace IsaWitness.ModelIface.Step.Export.L6MemFetch
open IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false

public section

export IsaWitness.ModelIface.Step.Leak.L3A (
  EventsPrefix
  NoSveData
  dataVATraceV3_nil
  dataVATraceV3_append
  noDataV3_of_events_eq
  noDataV3_refl
  noDataV3_trans
  leStore
  leStore_in
  leStore_out
  leVal_congr
  leVal_leStore
  wbMap_of_cfg
  wbMap_of_regs
)

end

end IsaWitness.ModelIface.Step.Export.L6MemFetch
