/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load1Routes : List Route :=
  [ ⟨(.slice 10 22 0b1101100100011111000011#22), 475⟩,
    ⟨(.slice 10 22 0b1101100100011111000111#22), 476⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110101000000#14) (.slice 13 1 0#1))), 484⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101110#9) (.slice 13 1 0#1))), 485⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001101010000001100#18)), 486⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101110#9) (.slice 12 4 0xC#4))), 487⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110101100000#14) (.slice 13 1 0#1))), 488⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101111#9) (.slice 13 1 0#1))), 489⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001101011000001100#18)), 490⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101111#9) (.slice 12 4 0xC#4))), 491⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110101000000#14) (.slice 13 1 1#1))), 492⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101110#9) (.slice 13 1 1#1))), 493⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001101010000001110#18)), 494⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101110#9) (.slice 12 4 0xE#4))), 495⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110101100000#14) (.slice 13 1 1#1))), 496⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101111#9) (.slice 13 1 1#1))), 497⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001101011000001110#18)), 498⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101111#9) (.slice 12 4 0xE#4))), 499⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110100000000#14) (.slice 13 1 0#1))), 500⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101100#9) (.slice 13 1 0#1))), 501⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110100100000#14) (.slice 13 1 0#1))), 502⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101101#9) (.slice 13 1 0#1))), 503⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110100000000#14) (.slice 13 1 1#1))), 504⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101100#9) (.slice 13 1 1#1))), 505⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110100100000#14) (.slice 13 1 1#1))), 506⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001101101#9) (.slice 13 1 1#1))), 507⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110001000000#14) (.slice 13 1 1#1))), 508⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100110#9) (.slice 13 1 1#1))), 509⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100010000001000#18)), 510⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100110#9) (.slice 12 4 0x8#4))), 511⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100010000000100#18)), 512⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100110#9) (.slice 12 4 0x4#4))), 513⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
