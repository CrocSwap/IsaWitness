/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg7Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 410⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100010#6))), 411⟩,
    ⟨(.both (.slice 22 10 0b0101111100#10) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 412⟩,
    ⟨(.both (.slice 23 9 0b010111111#9) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 413⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3C#8) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1)))), 414⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011111#7) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1)))), 415⟩,
    ⟨(.both (.slice 22 10 0b0111111100#10) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 416⟩,
    ⟨(.both (.slice 23 9 0b011111111#9) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 417⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0xBC#8) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1)))), 418⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011111#7) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1)))), 419⟩,
    ⟨(.both (.slice 21 11 0b01011110010#11) (.slice 10 6 0b000111#6)), 420⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b110111#6))), 421⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b000111#6))), 422⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110111#6)))), 423⟩,
    ⟨(.slice 10 22 0b0101111011111001110110#22), 424⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x876#12)), 425⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE76#20)), 426⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x876#12))), 427⟩,
    ⟨(.both (.slice 21 11 0b01011110010#11) (.slice 10 6 0b001111#6)), 428⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111111#6))), 429⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b001111#6))), 430⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111111#6)))), 431⟩,
    ⟨(.slice 10 22 0b0101111011111001111110#22), 432⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x87E#12)), 433⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x87A#12))), 434⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x87A#12))), 435⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x87E#12))), 436⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x87E#12))), 437⟩,
    ⟨(.both (.slice 23 9 0b000111100#9) (.slice 10 12 0xA30#12)), 438⟩,
    ⟨(.both (.slice 23 9 0b000111100#9) (.slice 10 12 0xA10#12)), 439⟩,
    ⟨(.both (.slice 23 9 0b000111100#9) (.slice 10 12 0xA70#12)), 440⟩,
    ⟨(.both (.slice 23 9 0b000111100#9) (.slice 10 12 0xA50#12)), 441⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E62#20)), 442⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x862#12))), 443⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE66#20)), 444⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x866#12))), 445⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E66#20)), 446⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x866#12))), 447⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E62#20)), 448⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x862#12))), 449⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
