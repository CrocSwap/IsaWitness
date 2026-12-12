/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.ImmView

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

theorem imm_law : TableLaw .dataProcImm immRoutes := by
  intro real inst w see
  rw [choose, winner_rank, List.flatMap_nil, List.nil_append, imm_view]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
