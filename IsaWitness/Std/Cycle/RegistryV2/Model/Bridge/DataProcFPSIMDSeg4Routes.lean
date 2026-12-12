/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg4Routes : List Route :=
  [ ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x8C0#12)), 297⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x85E#12))), 298⟩,
    ⟨(.slice 10 22 0b0101111001111001101110#22), 299⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0x86E#12)), 300⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E6E#20)), 301⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x86E#12))), 302⟩,
    ⟨(.slice 10 22 0b0111111001111001101110#22), 303⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0x86E#12)), 304⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E6E#20)), 305⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x86E#12))), 306⟩,
    ⟨(.slice 10 22 0b0101111001111001101010#22), 307⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0x86A#12)), 308⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E6A#20)), 309⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x86A#12))), 310⟩,
    ⟨(.slice 10 22 0b0111111001111001101010#22), 311⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0x86A#12)), 312⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E6A#20)), 313⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x86A#12))), 314⟩,
    ⟨(.slice 10 22 0b0101111011111001101010#22), 315⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x86A#12)), 316⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE6A#20)), 317⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x86A#12))), 318⟩,
    ⟨(.slice 10 22 0b0111111011111001101010#22), 319⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0x86A#12)), 320⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE6A#20)), 321⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x86A#12))), 322⟩,
    ⟨(.slice 10 22 0b0101111011111001101110#22), 323⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x86E#12)), 324⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE6E#20)), 325⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x86E#12))), 326⟩,
    ⟨(.slice 10 22 0b0111111011111001101110#22), 327⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0x86E#12)), 328⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE6E#20)), 329⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x86E#12))), 330⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x85A#12))), 331⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0x85A#12)), 332⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x85A#12))), 333⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 16 6 0b011000#6)), 334⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 16 6 0b011001#6)), 335⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 16 6 0b000010#6)), 336⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 16 6 0b000011#6)), 337⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
