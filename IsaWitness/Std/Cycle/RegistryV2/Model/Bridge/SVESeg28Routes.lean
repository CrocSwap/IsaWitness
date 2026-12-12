/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg28Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b10000100100#11) (.slice 13 3 0b100#3)), 2177⟩,
    ⟨(.both (.slice 21 11 0b11000100000#11) (.slice 13 3 0b110#3)), 2178⟩,
    ⟨(.both (.slice 21 11 0b11000100100#11) (.slice 13 3 0b110#3)), 2179⟩,
    ⟨(.both (.slice 21 11 0b11000101000#11) (.slice 13 3 0b110#3)), 2180⟩,
    ⟨(.both (.slice 21 11 0b11000101100#11) (.slice 13 3 0b110#3)), 2181⟩,
    ⟨(.both (.slice 21 11 0b11000100000#11) (.slice 13 3 0b100#3)), 2182⟩,
    ⟨(.both (.slice 21 11 0b11000100100#11) (.slice 13 3 0b100#3)), 2183⟩,
    ⟨(.both (.slice 21 11 0b11000101000#11) (.slice 13 3 0b100#3)), 2184⟩,
    ⟨(.both (.slice 21 11 0b11100100010#11) (.slice 13 3 0b001#3)), 2185⟩,
    ⟨(.both (.slice 21 11 0b11100100110#11) (.slice 13 3 0b001#3)), 2186⟩,
    ⟨(.both (.slice 21 11 0b11100101010#11) (.slice 13 3 0b001#3)), 2187⟩,
    ⟨(.both (.slice 21 11 0b11100100000#11) (.slice 13 3 0b001#3)), 2188⟩,
    ⟨(.both (.slice 21 11 0b11100100100#11) (.slice 13 3 0b001#3)), 2189⟩,
    ⟨(.both (.slice 21 11 0b11100101000#11) (.slice 13 3 0b001#3)), 2190⟩,
    ⟨(.both (.slice 21 11 0b11100101100#11) (.slice 13 3 0b001#3)), 2191⟩,
    ⟨(.both (.slice 21 11 0b11000100000#11) (.slice 13 3 0b101#3)), 2192⟩,
    ⟨(.both (.slice 21 11 0b11100100001#11) (.slice 13 3 0b001#3)), 2193⟩,
    ⟨(.slice 11 21 0b000001001011111101011#21), 2727⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 11 5 0b01011#5)), 2728⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 11 5 0b01011#5)), 2729⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
