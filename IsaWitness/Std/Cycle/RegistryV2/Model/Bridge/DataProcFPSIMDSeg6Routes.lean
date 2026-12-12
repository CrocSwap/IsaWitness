/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg6Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3AC32#20)), 375⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0xC32#12))), 376⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0xC3E#12)), 377⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0xC3E#12)), 378⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0xC3E#12)), 379⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0xC3E#12)), 380⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x38C3E#20)), 381⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0xC3E#12))), 382⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3AC3E#20)), 383⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0xC3E#12))), 384⟩,
    ⟨(.both (.slice 22 10 0b0101111100#10) (.both (.slice 12 4 0x1#4) (.slice 10 1 0#1))), 385⟩,
    ⟨(.both (.slice 23 9 0b010111111#9) (.both (.slice 12 4 0x1#4) (.slice 10 1 0#1))), 386⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3C#8) (.both (.slice 12 4 0x1#4) (.slice 10 1 0#1)))), 387⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011111#7) (.both (.slice 12 4 0x1#4) (.slice 10 1 0#1)))), 388⟩,
    ⟨(.both (.slice 22 10 0b0101111100#10) (.both (.slice 12 4 0x5#4) (.slice 10 1 0#1))), 389⟩,
    ⟨(.both (.slice 23 9 0b010111111#9) (.both (.slice 12 4 0x5#4) (.slice 10 1 0#1))), 390⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3C#8) (.both (.slice 12 4 0x5#4) (.slice 10 1 0#1)))), 391⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011111#7) (.both (.slice 12 4 0x5#4) (.slice 10 1 0#1)))), 392⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110010#9) (.slice 10 6 0b000011#6))), 393⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110011#6)))), 394⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110110#9) (.slice 10 6 0b000011#6))), 395⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110011#6)))), 396⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3E#8) (.both (.slice 12 4 0x0#4) (.slice 10 1 0#1)))), 397⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0xBE#8) (.both (.slice 12 4 0x8#4) (.slice 10 1 0#1)))), 398⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0x3E#8) (.both (.slice 12 4 0x4#4) (.slice 10 1 0#1)))), 399⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 22 8 0xBE#8) (.both (.slice 12 4 0xC#4) (.slice 10 1 0#1)))), 400⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110001#9) (.slice 10 6 0b111011#6))), 401⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110001#9) (.slice 10 6 0b110011#6))), 402⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110101#9) (.slice 10 6 0b111011#6))), 403⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110101#9) (.slice 10 6 0b110011#6))), 404⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 11 0b00111100000#11) (.slice 10 6 0b111111#6))), 405⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 19 10 0b0111100000#10) (.slice 10 6 0b111101#6))), 406⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 5 8 0x80#8))), 407⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110010#9) (.slice 10 6 0b000111#6))), 408⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110111#6)))), 409⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
