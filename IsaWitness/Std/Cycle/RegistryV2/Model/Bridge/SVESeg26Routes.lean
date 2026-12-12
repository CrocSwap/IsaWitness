/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg26Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b11000101011#11) (.slice 13 3 0b100#3)), 2090⟩,
    ⟨(.both (.slice 21 11 0b11000101011#11) (.slice 13 3 0b111#3)), 2091⟩,
    ⟨(.both (.slice 21 11 0b11000101011#11) (.slice 13 3 0b101#3)), 2092⟩,
    ⟨(.both (.slice 21 11 0b11000101111#11) (.slice 13 3 0b110#3)), 2093⟩,
    ⟨(.both (.slice 21 11 0b11000101111#11) (.slice 13 3 0b111#3)), 2094⟩,
    ⟨(.both (.slice 23 9 0b111001000#9) (.slice 13 3 0b010#3)), 2095⟩,
    ⟨(.both (.slice 23 9 0b111001001#9) (.slice 13 3 0b010#3)), 2096⟩,
    ⟨(.both (.slice 22 10 0b1110010101#10) (.slice 13 3 0b010#3)), 2097⟩,
    ⟨(.both (.slice 21 11 0b11100101111#11) (.slice 13 3 0b010#3)), 2098⟩,
    ⟨(.both (.slice 21 11 0b11100101000#11) (.slice 13 3 0b010#3)), 2099⟩,
    ⟨(.both (.slice 21 11 0b11100101110#11) (.slice 13 3 0b010#3)), 2100⟩,
    ⟨(.both (.slice 22 10 0b1110010110#10) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1))), 2101⟩,
    ⟨(.both (.slice 22 10 0b1110010110#10) (.slice 13 3 0b010#3)), 2102⟩,
    ⟨(.both (.slice 21 11 0b11100100000#11) (.slice 13 3 0b011#3)), 2103⟩,
    ⟨(.both (.slice 21 11 0b11100100100#11) (.slice 13 3 0b011#3)), 2104⟩,
    ⟨(.both (.slice 21 11 0b11100101000#11) (.slice 13 3 0b011#3)), 2105⟩,
    ⟨(.both (.slice 21 11 0b11100101100#11) (.slice 13 3 0b011#3)), 2106⟩,
    ⟨(.both (.slice 21 11 0b11100100001#11) (.slice 13 3 0b011#3)), 2107⟩,
    ⟨(.both (.slice 21 11 0b11100100101#11) (.slice 13 3 0b011#3)), 2108⟩,
    ⟨(.both (.slice 21 11 0b11100101001#11) (.slice 13 3 0b011#3)), 2109⟩,
    ⟨(.both (.slice 21 11 0b11100101101#11) (.slice 13 3 0b011#3)), 2110⟩,
    ⟨(.both (.slice 21 11 0b11100100010#11) (.slice 13 3 0b011#3)), 2111⟩,
    ⟨(.both (.slice 21 11 0b11100100110#11) (.slice 13 3 0b011#3)), 2112⟩,
    ⟨(.both (.slice 21 11 0b11100101010#11) (.slice 13 3 0b011#3)), 2113⟩,
    ⟨(.both (.slice 21 11 0b11100101110#11) (.slice 13 3 0b011#3)), 2114⟩,
    ⟨(.both (.slice 21 11 0b11100100011#11) (.slice 13 3 0b011#3)), 2115⟩,
    ⟨(.both (.slice 21 11 0b11100100111#11) (.slice 13 3 0b011#3)), 2116⟩,
    ⟨(.both (.slice 21 11 0b11100101011#11) (.slice 13 3 0b011#3)), 2117⟩,
    ⟨(.both (.slice 21 11 0b11100101111#11) (.slice 13 3 0b011#3)), 2118⟩,
    ⟨(.both (.slice 21 11 0b11100100011#11) (.slice 13 3 0b000#3)), 2119⟩,
    ⟨(.both (.slice 21 11 0b11100100101#11) (.slice 13 3 0b000#3)), 2120⟩,
    ⟨(.both (.slice 21 11 0b11100100111#11) (.slice 13 3 0b000#3)), 2121⟩,
    ⟨(.both (.slice 21 11 0b11100100000#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2122⟩,
    ⟨(.both (.slice 21 11 0b11100100100#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2123⟩,
    ⟨(.both (.slice 21 11 0b11100101000#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2124⟩,
    ⟨(.both (.slice 21 11 0b11100101100#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2125⟩,
    ⟨(.both (.slice 21 11 0b11100100010#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2126⟩,
    ⟨(.both (.slice 21 11 0b11100100110#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2127⟩,
    ⟨(.both (.slice 21 11 0b11100101010#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2128⟩,
    ⟨(.both (.slice 21 11 0b11100100101#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2129⟩,
    ⟨(.both (.slice 21 11 0b11100101001#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2130⟩,
    ⟨(.both (.slice 21 11 0b11100101101#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2131⟩,
    ⟨(.both (.slice 21 11 0b11100100111#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2132⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
