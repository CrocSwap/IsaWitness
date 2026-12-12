/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load7Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b00111000000#11) (.slice 10 2 0b00#2)), 688⟩,
    ⟨(.both (.slice 21 11 0b01111000000#11) (.slice 10 2 0b00#2)), 689⟩,
    ⟨(.slice 22 10 0b1111100110#10), 716⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 720⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 721⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 722⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 723⟩,
    ⟨(.both (.slice 24 8 0x59#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 724⟩,
    ⟨(.both (.slice 24 8 0x59#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 725⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 726⟩,
    ⟨(.both (.slice 24 8 0x59#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 727⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 728⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 729⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 730⟩,
    ⟨(.both (.slice 24 8 0x59#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 731⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6))), 732⟩,
    ⟨(.both (.slice 24 8 0x59#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6))), 733⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6))), 734⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6))), 735⟩,
    ⟨(.both (.slice 21 11 0b11111000101#11) (.both (.slice 14 1 1#1) (.both (.slice 10 2 0b10#2) (.slice 3 2 0b11#2)))), 743⟩,
    ⟨(.both (.slice 21 9 0b011001110#9) (.slice 10 4 0x1#4)), 787⟩,
    ⟨(.both (.slice 21 9 0b011001110#9) (.slice 10 4 0x9#4)), 788⟩,
    ⟨(.both (.slice 21 9 0b011001110#9) (.slice 10 4 0x5#4)), 789⟩,
    ⟨(.both (.slice 21 9 0b011001110#9) (.slice 10 4 0xD#4)), 790⟩,
    ⟨(.both (.slice 21 9 0b011101110#9) (.slice 10 4 0x1#4)), 792⟩,
    ⟨(.both (.slice 21 9 0b011101110#9) (.slice 10 4 0x9#4)), 793⟩,
    ⟨(.both (.slice 21 9 0b011101110#9) (.slice 10 4 0x5#4)), 794⟩,
    ⟨(.both (.slice 21 9 0b011101110#9) (.slice 10 4 0xD#4)), 795⟩,
    ⟨(.both (.slice 21 11 0b11011001101#11) (.slice 10 2 0b01#2)), 969⟩,
    ⟨(.both (.slice 21 11 0b11011001101#11) (.slice 10 2 0b11#2)), 970⟩,
    ⟨(.both (.slice 21 11 0b11011001101#11) (.slice 10 2 0b10#2)), 971⟩,
    ⟨(.slice 10 22 0b1111100000111111100100#22), 972⟩,
    ⟨(.both (.slice 21 11 0b11111000001#11) (.slice 10 6 0b101100#6)), 973⟩,
    ⟨(.both (.slice 21 11 0b11111000001#11) (.slice 10 6 0b101000#6)), 974⟩,
    ⟨(.both (.slice 21 11 0b11011001001#11) (.slice 10 2 0b01#2)), 975⟩,
    ⟨(.both (.slice 21 11 0b11011001001#11) (.slice 10 2 0b11#2)), 976⟩,
    ⟨(.both (.slice 21 11 0b11011001001#11) (.slice 10 2 0b10#2)), 977⟩,
    ⟨(.slice 10 22 0b1101100110100000000000#22), 978⟩,
    ⟨(.slice 22 10 0b0110100010#10), 979⟩,
    ⟨(.slice 22 10 0b0110100110#10), 980⟩,
    ⟨(.slice 22 10 0b0110100100#10), 981⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b011001000#9) (.both (.slice 13 3 0b000#3) (.slice 10 2 0b10#2)))), 982⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
