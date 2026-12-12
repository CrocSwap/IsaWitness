/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Group
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def groupCases : List (Guard × Group) :=
  [(.both (.slice 31 1 0#1) (.slice 25 4 0#4), .reserved),
   (.both (.slice 31 1 1#1) (.slice 25 4 0#4), .sme),
   (.slice 25 4 1#4, .unallocated1),
   (.slice 25 4 2#4, .sve),
   (.slice 25 4 3#4, .unallocated2),
   (.slice 26 3 4#3, .dataProcImm),
   (.slice 26 3 5#3, .branchExcSys),
   (.both (.slice 27 1 1#1) (.slice 25 1 0#1), .loadStore),
   (.slice 25 3 5#3, .dataProcReg)]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
