/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg10Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100101#6)))), 784⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0xE#4) (.slice 10 1 0#1)))), 785⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0xE#4) (.slice 10 1 0#1)))), 786⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b000000#6)), 796⟩,
    ⟨(.slice 10 22 0b0101111000101000000010#22), 797⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b001000#6)), 798⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b000100#6)), 799⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b001100#6)), 800⟩,
    ⟨(.slice 10 22 0b0101111000101000000110#22), 801⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b010000#6)), 802⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b010100#6)), 803⟩,
    ⟨(.slice 10 22 0b0101111000101000001010#22), 804⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b011000#6)), 805⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b100000#6)), 806⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b100001#6)), 807⟩,
    ⟨(.slice 10 22 0b1100111011000000100000#22), 808⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b100010#6)), 809⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000001#6)))), 810⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000001#6)))), 811⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b010101#6)), 812⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b010101#6))), 813⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x84E#12))), 814⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001001#6)))), 815⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001001#6)))), 816⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b010101#6)), 817⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b010101#6))), 818⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b110000#6)), 819⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b110001#6)), 820⟩,
    ⟨(.both (.slice 21 11 0b11001110010#11) (.slice 15 1 0#1)), 821⟩,
    ⟨(.both (.slice 21 11 0b11001110010#11) (.both (.slice 14 2 0b10#2) (.slice 10 2 0b00#2))), 822⟩,
    ⟨(.both (.slice 21 11 0b11001110010#11) (.both (.slice 14 2 0b10#2) (.slice 10 2 0b01#2))), 823⟩,
    ⟨(.both (.slice 21 11 0b11001110010#11) (.both (.slice 14 2 0b10#2) (.slice 10 2 0b10#2))), 824⟩,
    ⟨(.both (.slice 21 11 0b11001110010#11) (.both (.slice 14 2 0b10#2) (.slice 10 2 0b11#2))), 825⟩,
    ⟨(.slice 10 22 0b1100111011000000100001#22), 826⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b110010#6)), 827⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011001#6)))), 834⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011011#6)))), 835⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011001#6)))), 836⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011011#6)))), 837⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101001#6)))), 838⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101011#6)))), 839⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101001#6)))), 840⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101011#6)))), 841⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
