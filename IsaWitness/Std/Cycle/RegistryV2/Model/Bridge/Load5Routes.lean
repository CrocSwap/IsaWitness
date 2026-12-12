/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load5Routes : List Route :=
  [ ⟨(.slice 22 8 0xB0#8), 602⟩,
    ⟨(.slice 22 8 0xB3#8), 603⟩,
    ⟨(.slice 22 8 0xB7#8), 604⟩,
    ⟨(.slice 22 8 0xB5#8), 605⟩,
    ⟨(.slice 22 8 0xB2#8), 606⟩,
    ⟨(.slice 22 8 0xB6#8), 607⟩,
    ⟨(.slice 22 8 0xB4#8), 608⟩,
    ⟨(.slice 22 9 0b010100011#9), 609⟩,
    ⟨(.slice 22 9 0b010100111#9), 610⟩,
    ⟨(.slice 22 9 0b010100101#9), 611⟩,
    ⟨(.slice 22 10 0b0110100011#10), 612⟩,
    ⟨(.slice 22 10 0b0110100111#10), 613⟩,
    ⟨(.slice 22 10 0b0110100101#10), 614⟩,
    ⟨(.slice 22 9 0b010100010#9), 615⟩,
    ⟨(.slice 22 9 0b010100110#9), 616⟩,
    ⟨(.slice 22 9 0b010100100#9), 617⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b10#2) (.slice 10 2 0b01#2))), 618⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b10#2) (.slice 10 2 0b11#2))), 619⟩,
    ⟨(.both (.slice 24 6 0b111101#6) (.slice 22 1 1#1)), 620⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b00#2) (.slice 10 2 0b01#2))), 621⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b00#2) (.slice 10 2 0b11#2))), 622⟩,
    ⟨(.both (.slice 24 6 0b111101#6) (.slice 22 1 0#1)), 623⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 24 6 0b011000#6)), 624⟩,
    ⟨(.slice 24 8 0x98#8), 625⟩,
    ⟨(.slice 24 8 0xD8#8), 626⟩,
    ⟨(.slice 24 6 0b011100#6), 627⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000010#9) (.slice 10 2 0b01#2))), 628⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000010#9) (.slice 10 2 0b11#2))), 629⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 22 8 0xE5#8)), 630⟩,
    ⟨(.both (.slice 21 11 0b00111000010#11) (.slice 10 2 0b01#2)), 631⟩,
    ⟨(.both (.slice 21 11 0b00111000010#11) (.slice 10 2 0b11#2)), 632⟩,
    ⟨(.slice 22 10 0b0011100101#10), 633⟩,
    ⟨(.both (.slice 21 11 0b01111000010#11) (.slice 10 2 0b01#2)), 634⟩,
    ⟨(.both (.slice 21 11 0b01111000010#11) (.slice 10 2 0b11#2)), 635⟩,
    ⟨(.slice 22 10 0b0111100101#10), 636⟩,
    ⟨(.both (.slice 23 9 0b001110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b01#2))), 637⟩,
    ⟨(.both (.slice 23 9 0b001110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b11#2))), 638⟩,
    ⟨(.slice 23 9 0b001110011#9), 639⟩,
    ⟨(.both (.slice 23 9 0b011110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b01#2))), 640⟩,
    ⟨(.both (.slice 23 9 0b011110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b11#2))), 641⟩,
    ⟨(.slice 23 9 0b011110011#9), 642⟩,
    ⟨(.both (.slice 21 11 0b10111000100#11) (.slice 10 2 0b01#2)), 643⟩,
    ⟨(.both (.slice 21 11 0b10111000100#11) (.slice 10 2 0b11#2)), 644⟩,
    ⟨(.slice 22 10 0b1011100110#10), 645⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000000#9) (.slice 10 2 0b01#2))), 646⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000000#9) (.slice 10 2 0b11#2))), 647⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
