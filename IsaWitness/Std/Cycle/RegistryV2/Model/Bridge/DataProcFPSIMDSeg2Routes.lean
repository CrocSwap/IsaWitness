/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg2Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x83E#12))), 218⟩,
    ⟨(.both (.slice 21 11 0b01111110010#11) (.slice 10 6 0b001011#6)), 219⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111011#6))), 220⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b001011#6))), 221⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111011#6)))), 222⟩,
    ⟨(.both (.slice 21 11 0b01111110110#11) (.slice 10 6 0b001011#6)), 223⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111011#6))), 224⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b001011#6))), 225⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111011#6)))), 226⟩,
    ⟨(.both (.slice 21 11 0b01011110010#11) (.slice 10 6 0b001001#6)), 227⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6))), 228⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b001001#6))), 229⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6)))), 230⟩,
    ⟨(.both (.slice 21 11 0b01111110010#11) (.slice 10 6 0b001001#6)), 231⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6))), 232⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b001001#6))), 233⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6)))), 234⟩,
    ⟨(.both (.slice 21 11 0b01111110110#11) (.slice 10 6 0b001001#6)), 235⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6))), 236⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b001001#6))), 237⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111001#6)))), 238⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b000101#6))), 239⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110101#6)))), 240⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b000101#6))), 241⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110101#6)))), 242⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001010#6))), 243⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001110#6))), 244⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0xC36#12)), 245⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0xC36#12)), 246⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b111#3) (.slice 10 2 0b01#2))))), 247⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.both (.slice 10 2 0b01#2) (.slice 4 1 0#1)))), 248⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.both (.slice 10 2 0b01#2) (.slice 4 1 1#1)))), 249⟩,
    ⟨(.slice 10 22 0b0101111011111000110110#22), 250⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x836#12)), 251⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE36#20)), 252⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x836#12))), 253⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
