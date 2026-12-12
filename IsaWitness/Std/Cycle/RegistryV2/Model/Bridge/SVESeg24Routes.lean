/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg24Routes : List Route :=
  [ ⟨(.both (.slice 20 12 0xA52#12) (.slice 13 3 0b001#3)), 2019⟩,
    ⟨(.both (.slice 20 12 0xA5A#12) (.slice 13 3 0b001#3)), 2020⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 2021⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b000#3))), 2022⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 2023⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b001#3))), 2024⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 2025⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b000#3))), 2026⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 2027⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b001#3))), 2028⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 2029⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b000#3))), 2030⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 2031⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b001#3))), 2032⟩,
    ⟨(.both (.slice 23 9 0b110001011#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 2033⟩,
    ⟨(.both (.slice 23 9 0b110001011#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 2034⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1)))), 2035⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 0#1)))), 2036⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 0#1)))), 2037⟩,
    ⟨(.both (.slice 23 9 0b110001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 0#1)))), 2038⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 2039⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b000#3))), 2040⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 2041⟩,
    ⟨(.both (.slice 23 9 0b110001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b001#3))), 2042⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 2043⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b000#3))), 2044⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 2045⟩,
    ⟨(.both (.slice 23 9 0b110001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b001#3))), 2046⟩,
    ⟨(.both (.slice 23 9 0b110001011#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 2047⟩,
    ⟨(.both (.slice 23 9 0b110001011#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 2048⟩,
    ⟨(.both (.slice 21 11 0b11000100000#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 2049⟩,
    ⟨(.both (.slice 21 11 0b11000100100#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 2050⟩,
    ⟨(.both (.slice 21 11 0b11000101000#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 2051⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
