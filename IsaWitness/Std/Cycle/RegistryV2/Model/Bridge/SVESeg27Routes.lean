/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg27Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b11100101011#11) (.both (.slice 15 1 1#1) (.slice 13 1 0#1))), 2133⟩,
    ⟨(.both (.slice 21 11 0b11100100000#11) (.slice 13 3 0b101#3)), 2134⟩,
    ⟨(.both (.slice 21 11 0b11100100100#11) (.slice 13 3 0b101#3)), 2135⟩,
    ⟨(.both (.slice 21 11 0b11100101000#11) (.slice 13 3 0b101#3)), 2136⟩,
    ⟨(.both (.slice 21 11 0b11100101100#11) (.slice 13 3 0b101#3)), 2137⟩,
    ⟨(.both (.slice 21 11 0b11100100101#11) (.slice 13 3 0b101#3)), 2138⟩,
    ⟨(.both (.slice 21 11 0b11100101001#11) (.slice 13 3 0b101#3)), 2139⟩,
    ⟨(.both (.slice 21 11 0b11100101101#11) (.slice 13 3 0b101#3)), 2140⟩,
    ⟨(.both (.slice 21 11 0b11100100010#11) (.slice 13 3 0b101#3)), 2141⟩,
    ⟨(.both (.slice 21 11 0b11100100110#11) (.slice 13 3 0b101#3)), 2142⟩,
    ⟨(.both (.slice 21 11 0b11100101010#11) (.slice 13 3 0b101#3)), 2143⟩,
    ⟨(.both (.slice 21 11 0b11100101110#11) (.slice 13 3 0b101#3)), 2144⟩,
    ⟨(.both (.slice 21 11 0b11100100011#11) (.slice 13 3 0b101#3)), 2145⟩,
    ⟨(.both (.slice 21 11 0b11100100111#11) (.slice 13 3 0b101#3)), 2146⟩,
    ⟨(.both (.slice 21 11 0b11100101011#11) (.slice 13 3 0b101#3)), 2147⟩,
    ⟨(.both (.slice 23 9 0b111001000#9) (.both (.slice 20 1 0#1) (.slice 13 3 0b111#3))), 2148⟩,
    ⟨(.both (.slice 23 9 0b111001001#9) (.both (.slice 20 1 0#1) (.slice 13 3 0b111#3))), 2149⟩,
    ⟨(.both (.slice 22 10 0b1110010101#10) (.both (.slice 20 1 0#1) (.slice 13 3 0b111#3))), 2150⟩,
    ⟨(.both (.slice 20 12 0xE5E#12) (.slice 13 3 0b111#3)), 2151⟩,
    ⟨(.both (.slice 20 12 0xE50#12) (.slice 13 3 0b111#3)), 2152⟩,
    ⟨(.both (.slice 20 12 0xE5C#12) (.slice 13 3 0b111#3)), 2153⟩,
    ⟨(.both (.slice 20 12 0xE41#12) (.slice 13 3 0b111#3)), 2154⟩,
    ⟨(.both (.slice 20 12 0xE49#12) (.slice 13 3 0b111#3)), 2155⟩,
    ⟨(.both (.slice 20 12 0xE51#12) (.slice 13 3 0b111#3)), 2156⟩,
    ⟨(.both (.slice 20 12 0xE59#12) (.slice 13 3 0b111#3)), 2157⟩,
    ⟨(.both (.slice 20 12 0xE43#12) (.slice 13 3 0b111#3)), 2158⟩,
    ⟨(.both (.slice 20 12 0xE4B#12) (.slice 13 3 0b111#3)), 2159⟩,
    ⟨(.both (.slice 20 12 0xE53#12) (.slice 13 3 0b111#3)), 2160⟩,
    ⟨(.both (.slice 20 12 0xE5B#12) (.slice 13 3 0b111#3)), 2161⟩,
    ⟨(.both (.slice 20 12 0xE45#12) (.slice 13 3 0b111#3)), 2162⟩,
    ⟨(.both (.slice 20 12 0xE4D#12) (.slice 13 3 0b111#3)), 2163⟩,
    ⟨(.both (.slice 20 12 0xE55#12) (.slice 13 3 0b111#3)), 2164⟩,
    ⟨(.both (.slice 20 12 0xE5D#12) (.slice 13 3 0b111#3)), 2165⟩,
    ⟨(.both (.slice 20 12 0xE47#12) (.slice 13 3 0b111#3)), 2166⟩,
    ⟨(.both (.slice 20 12 0xE4F#12) (.slice 13 3 0b111#3)), 2167⟩,
    ⟨(.both (.slice 20 12 0xE57#12) (.slice 13 3 0b111#3)), 2168⟩,
    ⟨(.both (.slice 20 12 0xE5F#12) (.slice 13 3 0b111#3)), 2169⟩,
    ⟨(.both (.slice 20 12 0xE44#12) (.slice 13 3 0b000#3)), 2170⟩,
    ⟨(.both (.slice 20 12 0xE48#12) (.slice 13 3 0b000#3)), 2171⟩,
    ⟨(.both (.slice 20 12 0xE4C#12) (.slice 13 3 0b000#3)), 2172⟩,
    ⟨(.both (.slice 21 11 0b10000100000#11) (.slice 13 3 0b101#3)), 2173⟩,
    ⟨(.both (.slice 21 11 0b10000100100#11) (.slice 13 3 0b101#3)), 2174⟩,
    ⟨(.both (.slice 21 11 0b10000101000#11) (.slice 13 3 0b101#3)), 2175⟩,
    ⟨(.both (.slice 21 11 0b10000100000#11) (.slice 13 3 0b100#3)), 2176⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
