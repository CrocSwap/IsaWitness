/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load3Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6))), 548⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x35061#20)), 549⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x34061#20)), 550⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0xE2FF0#20)), 551⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x67002#20)), 552⟩,
    ⟨(.slice 10 22 0b0011100010111111110000#22), 553⟩,
    ⟨(.slice 10 22 0b0111100010111111110000#22), 554⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b011001010#9) (.slice 10 2 0b00#2))), 555⟩,
    ⟨(.both (.slice 21 11 0b00011001010#11) (.slice 10 2 0b00#2)), 556⟩,
    ⟨(.both (.slice 21 11 0b01011001010#11) (.slice 10 2 0b00#2)), 557⟩,
    ⟨(.both (.slice 23 9 0b000110011#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b00#2))), 558⟩,
    ⟨(.both (.slice 23 9 0b010110011#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b00#2))), 559⟩,
    ⟨(.both (.slice 21 11 0b10011001100#11) (.slice 10 2 0b00#2)), 560⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b011001000#9) (.slice 10 2 0b00#2))), 561⟩,
    ⟨(.both (.slice 21 11 0b00011001000#11) (.slice 10 2 0b00#2)), 562⟩,
    ⟨(.both (.slice 21 11 0b01011001000#11) (.slice 10 2 0b00#2)), 563⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 2 0b10#2) (.slice 10 2 0b10#2))), 564⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 2 0b00#2) (.slice 10 2 0b10#2))), 565⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x237FF#20)), 566⟩,
    ⟨(.slice 10 22 0b0000100011011111111111#22), 567⟩,
    ⟨(.slice 10 22 0b0100100011011111111111#22), 568⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x237DF#20)), 569⟩,
    ⟨(.slice 10 22 0b0000100011011111011111#22), 570⟩,
    ⟨(.slice 10 22 0b0100100011011111011111#22), 571⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x227DF#20)), 572⟩,
    ⟨(.slice 10 22 0b0000100010011111011111#22), 573⟩,
    ⟨(.slice 10 22 0b0100100010011111011111#22), 574⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 10 20 0x227FF#20)), 575⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
