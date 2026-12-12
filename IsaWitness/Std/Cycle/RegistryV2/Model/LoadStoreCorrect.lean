/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.LoadStoreRun
public import IsaWitness.Std.Cycle.RegistryV2.Model.RunCorrect
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load0Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load1Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load2Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load3Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load4Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load5Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load6Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load7Eq
public import IsaWitness.Std.Cycle.RegistryV2.Model.Load8Eq
public import ArmFull.Fn.M1547

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

theorem loadStore_correct (pc : Int) (w : BitVec 32) :
    __DecodeA64_LoadStore pc w = loadStoreRun w := by
  change chain (__DecodeA64_LoadStore__seg8 pc w) [
    __DecodeA64_LoadStore__seg0 pc w,
    __DecodeA64_LoadStore__seg1 pc w,
    __DecodeA64_LoadStore__seg2 pc w,
    __DecodeA64_LoadStore__seg3 pc w,
    __DecodeA64_LoadStore__seg4 pc w,
    __DecodeA64_LoadStore__seg5 pc w,
    __DecodeA64_LoadStore__seg6 pc w,
    __DecodeA64_LoadStore__seg7 pc w] = _
  simp only [load0_eq,
    load1_eq,
    load2_eq,
    load3_eq,
    load4_eq,
    load5_eq,
    load6_eq,
    load7_eq,
    load8_eq, run_correct]
  rfl

end
end IsaWitness.Std.Cycle.RegistryV2.Model
