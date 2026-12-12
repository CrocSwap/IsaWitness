/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcRegView

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem dataProcReg_law : TableLaw .dataProcReg dataProcRegRoutes := by
  intro real inst w see
  rw [choose, winner_rank, List.flatMap_nil, List.nil_append, dataProcReg_view]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
