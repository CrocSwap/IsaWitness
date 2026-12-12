/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load6Routes : List Route :=
  [ ⟨(.both (.slice 31 1 1#1) (.slice 22 8 0xE4#8)), 648⟩,
    ⟨(.both (.slice 21 11 0b00111000000#11) (.slice 10 2 0b01#2)), 649⟩,
    ⟨(.both (.slice 21 11 0b00111000000#11) (.slice 10 2 0b11#2)), 650⟩,
    ⟨(.slice 22 10 0b0011100100#10), 651⟩,
    ⟨(.both (.slice 21 11 0b01111000000#11) (.slice 10 2 0b01#2)), 652⟩,
    ⟨(.both (.slice 21 11 0b01111000000#11) (.slice 10 2 0b11#2)), 653⟩,
    ⟨(.slice 22 10 0b0111100100#10), 654⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000011#9) (.slice 10 2 0b10#2))), 655⟩,
    ⟨(.both (.slice 21 11 0b00111000011#11) (.slice 10 2 0b10#2)), 656⟩,
    ⟨(.both (.slice 21 11 0b01111000011#11) (.slice 10 2 0b10#2)), 657⟩,
    ⟨(.both (.slice 23 9 0b001110001#9) (.both (.slice 21 1 1#1) (.slice 10 2 0b10#2))), 658⟩,
    ⟨(.both (.slice 23 9 0b011110001#9) (.both (.slice 21 1 1#1) (.slice 10 2 0b10#2))), 659⟩,
    ⟨(.both (.slice 21 11 0b10111000101#11) (.slice 10 2 0b10#2)), 660⟩,
    ⟨(.both (.both (.slice 21 11 0b11111000101#11) (.both (.slice 14 1 1#1) (.slice 10 2 0b10#2))) (.invert (.slice 3 2 3#2))), 661⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000001#9) (.slice 10 2 0b10#2))), 662⟩,
    ⟨(.both (.slice 21 11 0b00111000001#11) (.slice 10 2 0b10#2)), 663⟩,
    ⟨(.both (.slice 21 11 0b01111000001#11) (.slice 10 2 0b10#2)), 664⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b11#2) (.slice 10 2 0b10#2))), 665⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b01#2) (.slice 10 2 0b10#2))), 666⟩,
    ⟨(.both (.slice 24 8 0xF8#8) (.both (.slice 21 1 1#1) (.slice 10 1 1#1))), 667⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6))), 668⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000010#9) (.slice 10 2 0b10#2))), 669⟩,
    ⟨(.both (.slice 21 11 0b00111000010#11) (.slice 10 2 0b10#2)), 670⟩,
    ⟨(.both (.slice 21 11 0b01111000010#11) (.slice 10 2 0b10#2)), 671⟩,
    ⟨(.both (.slice 23 9 0b001110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b10#2))), 672⟩,
    ⟨(.both (.slice 23 9 0b011110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b10#2))), 673⟩,
    ⟨(.both (.slice 21 11 0b10111000100#11) (.slice 10 2 0b10#2)), 674⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000000#9) (.slice 10 2 0b10#2))), 675⟩,
    ⟨(.both (.slice 21 11 0b00111000000#11) (.slice 10 2 0b10#2)), 676⟩,
    ⟨(.both (.slice 21 11 0b01111000000#11) (.slice 10 2 0b10#2)), 677⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b10#2) (.slice 10 2 0b00#2))), 678⟩,
    ⟨(.both (.slice 24 6 0b111100#6) (.both (.slice 21 2 0b00#2) (.slice 10 2 0b00#2))), 679⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000010#9) (.slice 10 2 0b00#2))), 680⟩,
    ⟨(.both (.slice 21 11 0b00111000010#11) (.slice 10 2 0b00#2)), 681⟩,
    ⟨(.both (.slice 21 11 0b01111000010#11) (.slice 10 2 0b00#2)), 682⟩,
    ⟨(.both (.slice 23 9 0b001110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b00#2))), 683⟩,
    ⟨(.both (.slice 23 9 0b011110001#9) (.both (.slice 21 1 0#1) (.slice 10 2 0b00#2))), 684⟩,
    ⟨(.both (.slice 21 11 0b10111000100#11) (.slice 10 2 0b00#2)), 685⟩,
    ⟨(.both (.slice 21 11 0b11111000100#11) (.slice 10 2 0b00#2)), 686⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 21 9 0b111000000#9) (.slice 10 2 0b00#2))), 687⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
