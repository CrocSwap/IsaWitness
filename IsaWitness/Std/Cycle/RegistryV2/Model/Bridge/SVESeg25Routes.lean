/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg25Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b11000101100#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 2052⟩,
    ⟨(.both (.slice 21 11 0b11000100001#11) (.slice 13 3 0b110#3)), 2053⟩,
    ⟨(.both (.slice 21 11 0b11000100001#11) (.slice 13 3 0b100#3)), 2054⟩,
    ⟨(.both (.slice 21 11 0b11000100001#11) (.slice 13 3 0b111#3)), 2055⟩,
    ⟨(.both (.slice 21 11 0b11000100001#11) (.slice 13 3 0b101#3)), 2056⟩,
    ⟨(.both (.slice 21 11 0b11000100101#11) (.slice 13 3 0b110#3)), 2057⟩,
    ⟨(.both (.slice 21 11 0b11000100101#11) (.slice 13 3 0b100#3)), 2058⟩,
    ⟨(.both (.slice 21 11 0b11000100101#11) (.slice 13 3 0b111#3)), 2059⟩,
    ⟨(.both (.slice 21 11 0b11000100101#11) (.slice 13 3 0b101#3)), 2060⟩,
    ⟨(.both (.slice 21 11 0b11000101001#11) (.slice 13 3 0b110#3)), 2061⟩,
    ⟨(.both (.slice 21 11 0b11000101001#11) (.slice 13 3 0b100#3)), 2062⟩,
    ⟨(.both (.slice 21 11 0b11000101001#11) (.slice 13 3 0b111#3)), 2063⟩,
    ⟨(.both (.slice 21 11 0b11000101001#11) (.slice 13 3 0b101#3)), 2064⟩,
    ⟨(.both (.slice 21 11 0b11000101101#11) (.slice 13 3 0b110#3)), 2065⟩,
    ⟨(.both (.slice 21 11 0b11000101101#11) (.slice 13 3 0b111#3)), 2066⟩,
    ⟨(.both (.slice 21 11 0b11000100010#11) (.slice 13 3 0b110#3)), 2067⟩,
    ⟨(.both (.slice 21 11 0b11000100010#11) (.slice 13 3 0b100#3)), 2068⟩,
    ⟨(.both (.slice 21 11 0b11000100010#11) (.slice 13 3 0b111#3)), 2069⟩,
    ⟨(.both (.slice 21 11 0b11000100010#11) (.slice 13 3 0b101#3)), 2070⟩,
    ⟨(.both (.slice 21 11 0b11000100110#11) (.slice 13 3 0b110#3)), 2071⟩,
    ⟨(.both (.slice 21 11 0b11000100110#11) (.slice 13 3 0b100#3)), 2072⟩,
    ⟨(.both (.slice 21 11 0b11000100110#11) (.slice 13 3 0b111#3)), 2073⟩,
    ⟨(.both (.slice 21 11 0b11000100110#11) (.slice 13 3 0b101#3)), 2074⟩,
    ⟨(.both (.slice 21 11 0b11000101010#11) (.slice 13 3 0b110#3)), 2075⟩,
    ⟨(.both (.slice 21 11 0b11000101010#11) (.slice 13 3 0b100#3)), 2076⟩,
    ⟨(.both (.slice 21 11 0b11000101010#11) (.slice 13 3 0b111#3)), 2077⟩,
    ⟨(.both (.slice 21 11 0b11000101010#11) (.slice 13 3 0b101#3)), 2078⟩,
    ⟨(.both (.slice 21 11 0b11000101110#11) (.slice 13 3 0b110#3)), 2079⟩,
    ⟨(.both (.slice 21 11 0b11000101110#11) (.slice 13 3 0b111#3)), 2080⟩,
    ⟨(.both (.slice 21 11 0b11000100011#11) (.both (.slice 13 3 0b100#3) (.slice 4 1 0#1))), 2081⟩,
    ⟨(.both (.slice 21 11 0b11000100011#11) (.both (.slice 13 3 0b101#3) (.slice 4 1 0#1))), 2082⟩,
    ⟨(.both (.slice 21 11 0b11000100011#11) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1))), 2083⟩,
    ⟨(.both (.slice 21 11 0b11000100011#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 2084⟩,
    ⟨(.both (.slice 21 11 0b11000100111#11) (.slice 13 3 0b110#3)), 2085⟩,
    ⟨(.both (.slice 21 11 0b11000100111#11) (.slice 13 3 0b100#3)), 2086⟩,
    ⟨(.both (.slice 21 11 0b11000100111#11) (.slice 13 3 0b111#3)), 2087⟩,
    ⟨(.both (.slice 21 11 0b11000100111#11) (.slice 13 3 0b101#3)), 2088⟩,
    ⟨(.both (.slice 21 11 0b11000101011#11) (.slice 13 3 0b110#3)), 2089⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
