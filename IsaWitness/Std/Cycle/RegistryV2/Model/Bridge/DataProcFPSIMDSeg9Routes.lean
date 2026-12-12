/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg9Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b100001#6))), 745⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011111#6)))), 746⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011101#6)))), 747⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011111#6)))), 748⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011101#6)))), 749⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010100#6)))), 750⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6)))), 751⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010100#6)))), 752⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6)))), 753⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x81A#12))), 754⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x80A#12))), 755⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x81A#12))), 756⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x80A#12))), 757⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6)))), 758⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6)))), 759⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6)))), 760⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6)))), 761⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0xC0E#12))), 762⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0xC0E#12))), 763⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6)))), 764⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6)))), 765⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6)))), 766⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6)))), 767⟩,
    ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b111001#6)), 769⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b111001#6))), 770⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b111001#6)), 771⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b111001#6))), 772⟩,
    ⟨(.slice 10 22 0b0101111001111001110110#22), 773⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0x876#12)), 774⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E76#20)), 775⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x876#12))), 776⟩,
    ⟨(.slice 10 22 0b0111111001111001110110#22), 777⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0x876#12)), 778⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E76#20)), 779⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x876#12))), 780⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100101#6)))), 783⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
