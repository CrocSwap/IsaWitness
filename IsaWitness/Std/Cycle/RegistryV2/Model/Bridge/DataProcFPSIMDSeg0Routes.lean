/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg0Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x82E#12)), 2⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x82E#12))), 3⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x82E#12)), 4⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x82E#12))), 5⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100001#6))), 10⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100001#6)))), 11⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100001#6))), 12⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100001#6)))), 13⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6)))), 27⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6)))), 28⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6)))), 29⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6)))), 30⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101111#6)))), 31⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0xC6E#12)), 32⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0xC6E#12))), 33⟩,
    ⟨(.slice 10 22 0b0100111000101000010110#22), 36⟩,
    ⟨(.slice 10 22 0b0100111000101000010010#22), 37⟩,
    ⟨(.slice 10 22 0b0100111000101000011110#22), 38⟩,
    ⟨(.slice 10 22 0b0100111000101000011010#22), 39⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110001#9) (.slice 10 6 0b000111#6))), 44⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110011#9) (.slice 10 6 0b000111#6))), 45⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110111#9) (.slice 10 6 0b000111#6))), 46⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110101#9) (.slice 10 6 0b000111#6))), 47⟩,
    ⟨(.both (.slice 21 11 0b11001110001#11) (.slice 15 1 0#1)), 71⟩,
    ⟨(.slice 10 22 0b0001111001100011010000#22), 72⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3A85A#20)), 73⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3D#8) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1)))), 74⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b111111#6))), 75⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3F#8) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1)))), 79⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b111111#6))), 80⟩,
    ⟨(.both (.slice 21 11 0b01101110010#11) (.slice 10 6 0b111011#6)), 81⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 11 0b10111100000#11) (.slice 10 3 0b101#3))), 82⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 10 0b0111100000#10) (.slice 10 2 0b01#2))), 83⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 11 0b10111100000#11) (.slice 10 2 0b01#2))), 84⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 11 0b00111100000#11) (.slice 10 3 0b101#3))), 85⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110111#9) (.slice 10 6 0b000111#6))), 86⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110101#9) (.slice 10 6 0b000111#6))), 87⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110011#9) (.slice 10 6 0b000111#6))), 88⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110001#9) (.slice 10 6 0b000111#6))), 89⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
