/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load0View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load1View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load2View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load3View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load4View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load5View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load6View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load7View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Load8View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LoadStoreRoutes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TestsAppend

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem loadStore_law : TableLaw .loadStore loadStoreRoutes := by
  intro real inst w see
  rw [choose, winner_rank]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    loadStoreRoutes, tests_append, load0_view,
    load1_view,
    load2_view,
    load3_view,
    load4_view,
    load5_view,
    load6_view,
    load7_view,
    load8_view]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
