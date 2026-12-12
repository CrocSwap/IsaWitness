/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg8Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE62#20)), 450⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x862#12))), 451⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E66#20)), 452⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x866#12))), 453⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE66#20)), 454⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x866#12))), 455⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x990#12)), 456⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x9F0#12)), 457⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x950#12)), 458⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x910#12)), 459⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x930#12)), 460⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x9D0#12)), 461⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x970#12)), 462⟩,
    ⟨(.slice 10 22 0b0111111011111001110110#22), 463⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0x876#12)), 464⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE76#20)), 465⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x876#12))), 466⟩,
    ⟨(.both (.slice 21 11 0b01011110110#11) (.slice 10 6 0b001111#6)), 467⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111111#6))), 468⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110110#9) (.slice 10 6 0b001111#6))), 469⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111111#6)))), 470⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE7E#20)), 471⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x87E#12))), 472⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110110#9) (.slice 10 6 0b000101#6))), 473⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110101#6)))), 474⟩,
    ⟨(.both (.slice 21 11 0b01101110000#11) (.both (.slice 15 1 0#1) (.slice 10 1 1#1))), 480⟩,
    ⟨(.both (.slice 21 11 0b01001110000#11) (.slice 10 6 0b000111#6)), 481⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100101#6)))), 692⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100101#6)))), 693⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0x0#4) (.slice 10 1 0#1)))), 694⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0x4#4) (.slice 10 1 0#1)))), 695⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100111#6)))), 704⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100111#6)))), 705⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0x8#4) (.slice 10 1 0#1)))), 706⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB8816#20)), 707⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b111000#6)))), 715⟩,
    ⟨(.both (.slice 21 11 0b11001110011#11) (.slice 10 6 0b100011#6)), 717⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9816#20)), 718⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x806#12))), 739⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x802#12))), 740⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x802#12))), 741⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b100011#6))), 744⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
