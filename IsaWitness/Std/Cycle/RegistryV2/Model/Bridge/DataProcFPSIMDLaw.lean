/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg0View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg1View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg2View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg3View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg4View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg5View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg6View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg7View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg8View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg9View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg10View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg11View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg12View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg13View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg14View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDSeg15View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDRoutes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TestsAppend

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem dataProcFPSIMD_law : TableLaw .dataProcFPSIMD dataProcFPSIMDRoutes := by
  intro real inst w see
  rw [choose, winner_rank]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    dataProcFPSIMDRoutes, tests_append, dataProcFPSIMDSeg0_view,
    dataProcFPSIMDSeg1_view,
    dataProcFPSIMDSeg2_view,
    dataProcFPSIMDSeg3_view,
    dataProcFPSIMDSeg4_view,
    dataProcFPSIMDSeg5_view,
    dataProcFPSIMDSeg6_view,
    dataProcFPSIMDSeg7_view,
    dataProcFPSIMDSeg8_view,
    dataProcFPSIMDSeg9_view,
    dataProcFPSIMDSeg10_view,
    dataProcFPSIMDSeg11_view,
    dataProcFPSIMDSeg12_view,
    dataProcFPSIMDSeg13_view,
    dataProcFPSIMDSeg14_view,
    dataProcFPSIMDSeg15_view]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
