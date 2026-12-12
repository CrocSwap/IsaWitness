/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg0View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg1View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg2View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg3View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg4View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg5View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg6View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg7View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg8View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg9View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg10View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg11View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg12View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg13View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg14View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg15View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg16View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg17View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg18View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg19View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg20View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg21View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg22View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg23View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg24View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg25View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg26View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg27View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SVESeg28View
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SveRoutes
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TestsAppend

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem sve_law : TableLaw .sve sveRoutes := by
  intro real inst w see
  rw [choose, winner_rank]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    sveRoutes, tests_append, sVESeg0_view,
    sVESeg1_view,
    sVESeg2_view,
    sVESeg3_view,
    sVESeg4_view,
    sVESeg5_view,
    sVESeg6_view,
    sVESeg7_view,
    sVESeg8_view,
    sVESeg9_view,
    sVESeg10_view,
    sVESeg11_view,
    sVESeg12_view,
    sVESeg13_view,
    sVESeg14_view,
    sVESeg15_view,
    sVESeg16_view,
    sVESeg17_view,
    sVESeg18_view,
    sVESeg19_view,
    sVESeg20_view,
    sVESeg21_view,
    sVESeg22_view,
    sVESeg23_view,
    sVESeg24_view,
    sVESeg25_view,
    sVESeg26_view,
    sVESeg27_view,
    sVESeg28_view]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
