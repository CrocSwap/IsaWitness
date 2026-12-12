/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg14Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b010001#6))), 950⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b001001#6)), 951⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b001001#6))), 952⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b001101#6)), 953⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b001101#6))), 954⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b000001#6)), 955⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b000001#6))), 956⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b000101#6)), 957⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b000101#6))), 958⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b001001#6)), 959⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b001001#6))), 960⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b001101#6)), 961⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b001101#6))), 962⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b000001#6)), 963⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b000001#6))), 964⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b000101#6)), 965⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b000101#6))), 966⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b101001#6))), 967⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b101001#6))), 968⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3C#8) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1)))), 993⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3E#8) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1)))), 994⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x80E#12)), 995⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x80E#12))), 996⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x80E#12)), 997⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x80E#12))), 998⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.both (.slice 15 1 0#1) (.slice 10 3 0b000#3)))), 1007⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.both (.slice 15 1 0#1) (.slice 10 3 0b100#3)))), 1008⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b001010#6)))), 1013⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b011010#6)))), 1014⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.slice 10 6 0b001111#6))), 1022⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x872#12))), 1023⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x872#12))), 1024⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110100#9) (.slice 10 6 0b100111#6))), 1025⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b000110#6)))), 1026⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b010110#6)))), 1027⟩,
    ⟨(.slice 21 11 0b11001110100#11), 1031⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
