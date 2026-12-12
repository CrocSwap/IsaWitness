/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg13Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010011#6))), 913⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010011#6)))), 914⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010101#6))), 915⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010101#6)))), 916⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010001#6))), 917⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010001#6)))), 918⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b100111#6)), 919⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b100111#6))), 920⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b100101#6)), 921⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b100101#6))), 922⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b100111#6)), 923⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b100111#6))), 924⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b100101#6)), 925⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b100101#6))), 926⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b100011#6)), 927⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b100011#6))), 928⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b100001#6)), 929⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b100001#6))), 930⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b011101#6)), 931⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b011101#6))), 932⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b011001#6)), 933⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b011001#6))), 934⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b011101#6)), 935⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b011101#6))), 936⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6))), 937⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6)))), 938⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6))), 939⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6)))), 940⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x852#12)), 941⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x852#12))), 942⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x852#12)), 943⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x852#12))), 944⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x84A#12)), 945⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x84A#12))), 946⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000101#6)))), 947⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000101#6)))), 948⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b010001#6)), 949⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
