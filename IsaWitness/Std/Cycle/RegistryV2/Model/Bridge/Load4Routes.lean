/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load4Routes : List Route :=
  [ ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x66002#20)), 576⟩,
    ⟨(.slice 10 22 0b0000100010011111111111#22), 577⟩,
    ⟨(.slice 10 22 0b0100100010011111111111#22), 578⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 15 15 0b001000011111111#15)), 579⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 15 15 0b001000011111110#15)), 580⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b001000001#9) (.slice 15 1 1#1))), 581⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b001000001#9) (.slice 15 1 0#1))), 582⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x217FF#20)), 583⟩,
    ⟨(.slice 10 22 0b0000100001011111111111#22), 584⟩,
    ⟨(.slice 10 22 0b0100100001011111111111#22), 585⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x217DF#20)), 586⟩,
    ⟨(.slice 10 22 0b0000100001011111011111#22), 587⟩,
    ⟨(.slice 10 22 0b0100100001011111011111#22), 588⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b001000000#9) (.slice 10 6 0b111111#6))), 589⟩,
    ⟨(.both (.slice 21 11 0b00001000000#11) (.slice 10 6 0b111111#6)), 590⟩,
    ⟨(.both (.slice 21 11 0b01001000000#11) (.slice 10 6 0b111111#6)), 591⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b001000000#9) (.slice 10 6 0b011111#6))), 592⟩,
    ⟨(.both (.slice 21 11 0b00001000000#11) (.slice 10 6 0b011111#6)), 593⟩,
    ⟨(.both (.slice 21 11 0b01001000000#11) (.slice 10 6 0b011111#6)), 594⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 595⟩,
    ⟨(.both (.slice 21 11 0b11011001011#11) (.slice 10 2 0b00#2)), 596⟩,
    ⟨(.slice 10 22 0b1101100111100000000000#22), 597⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b011001010#9) (.both (.slice 13 3 0b000#3) (.slice 10 2 0b10#2)))), 598⟩,
    ⟨(.slice 22 9 0b010100001#9), 599⟩,
    ⟨(.slice 22 9 0b010100000#9), 600⟩,
    ⟨(.slice 22 8 0xB1#8), 601⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
