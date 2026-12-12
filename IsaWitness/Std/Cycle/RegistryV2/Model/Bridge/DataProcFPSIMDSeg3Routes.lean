/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg3Routes : List Route :=
  [ ⟨(.slice 10 22 0b0111111011111000110010#22), 254⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0x832#12)), 255⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE32#20)), 256⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x832#12))), 257⟩,
    ⟨(.slice 10 22 0b0101111011111000110010#22), 258⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x832#12)), 259⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE32#20)), 260⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x832#12))), 261⟩,
    ⟨(.slice 10 22 0b0111111011111000110110#22), 262⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.slice 10 12 0x836#12)), 263⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE36#20)), 264⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.slice 10 12 0x836#12))), 265⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b110#3) (.slice 10 1 1#1))))), 266⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 15 1 0#1) (.both (.slice 12 1 1#1) (.slice 10 1 0#1))))), 267⟩,
    ⟨(.slice 10 22 0b0101111011111000111010#22), 268⟩,
    ⟨(.both (.slice 23 9 0b010111101#9) (.slice 10 12 0x83A#12)), 269⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE3A#20)), 270⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x83A#12))), 271⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001000#6) (.both (.slice 4 1 0#1) (.slice 0 3 0b000#3))))), 272⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001000#6) (.both (.slice 4 1 1#1) (.slice 0 3 0b000#3))))), 273⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 21 1 1#1) (.slice 10 2 0b11#2))), 274⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.both (.slice 17 5 0b10001#5) (.slice 10 5 0b10000#5))), 275⟩,
    ⟨(.slice 10 22 0b0101111001111001110010#22), 276⟩,
    ⟨(.both (.slice 23 9 0b010111100#9) (.slice 10 12 0x872#12)), 277⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x39E72#20)), 278⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011100#7) (.slice 10 12 0x872#12))), 279⟩,
    ⟨(.slice 10 22 0b0111111001111001110010#22), 280⟩,
    ⟨(.both (.slice 23 9 0b011111100#9) (.slice 10 12 0x872#12)), 281⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xB9E72#20)), 282⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011100#7) (.slice 10 12 0x872#12))), 283⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x900#12)), 284⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x940#12)), 285⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xC00#12)), 286⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xC40#12)), 287⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x800#12)), 288⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x840#12)), 289⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xA00#12)), 290⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xA40#12)), 291⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xE00#12)), 292⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0xE40#12)), 293⟩,
    ⟨(.slice 10 22 0b0001111001111110000000#22), 294⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.both (.slice 20 2 0b10#2) (.both (.slice 17 2 0b11#2) (.slice 10 6 0b000000#6)))), 295⟩,
    ⟨(.both (.slice 24 7 0b0011110#7) (.slice 10 12 0x880#12)), 296⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
