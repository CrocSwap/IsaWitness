/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg5Routes : List Route :=
  [ ⟨(.both (.slice 23 9 0b010111110#9) (.slice 10 6 0b111111#6)), 338⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011110#7) (.slice 10 6 0b111111#6))), 339⟩,
    ⟨(.both (.slice 23 9 0b011111110#9) (.slice 10 6 0b111111#6)), 340⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011110#7) (.slice 10 6 0b111111#6))), 341⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b001111#6))), 342⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111111#6)))), 343⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000110#6))), 344⟩,
    ⟨(.both (.slice 24 8 0x1F#8) (.both (.slice 21 1 0#1) (.slice 15 1 0#1))), 345⟩,
    ⟨(.both (.slice 24 8 0x1F#8) (.both (.slice 21 1 0#1) (.slice 15 1 1#1))), 346⟩,
    ⟨(.both (.slice 24 8 0x1F#8) (.both (.slice 21 1 1#1) (.slice 15 1 0#1))), 347⟩,
    ⟨(.both (.slice 24 8 0x1F#8) (.both (.slice 21 1 1#1) (.slice 15 1 1#1))), 348⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010010#6))), 349⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011010#6))), 350⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010110#6))), 351⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011110#6))), 352⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b001101#6))), 353⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111101#6)))), 354⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b001101#6))), 355⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111101#6)))), 356⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110110#9) (.slice 10 6 0b001101#6))), 357⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111101#6)))), 358⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b001101#6))), 359⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b111101#6)))), 360⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b000001#6))), 361⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110001#6)))), 362⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b000001#6))), 363⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110001#6)))), 364⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110110#9) (.slice 10 6 0b000001#6))), 365⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110001#6)))), 366⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b000001#6))), 367⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110001#6)))), 368⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0xC32#12)), 369⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0xC32#12)), 370⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0xC32#12)), 371⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0xC32#12)), 372⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x38C32#20)), 373⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0xC32#12))), 374⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
