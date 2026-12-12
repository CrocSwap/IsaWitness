/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcRegRoutes : List Route :=
  [ ⟨(.slice 10 21 0b101101011000000001000#21), 1⟩,
    ⟨(.both (.slice 21 10 0b0011010000#10) (.slice 10 6 0b000000#6)), 6⟩,
    ⟨(.both (.slice 21 10 0b0111010000#10) (.slice 10 6 0b000000#6)), 7⟩,
    ⟨(.both (.slice 21 10 0b1011010000#10) (.slice 10 6 0b000000#6)), 8⟩,
    ⟨(.both (.slice 21 10 0b1111010000#10) (.slice 10 6 0b000000#6)), 9⟩,
    ⟨(.both (.slice 24 7 0b0001011#7) (.slice 21 1 0#1)), 14⟩,
    ⟨(.both (.slice 24 7 0b0101011#7) (.slice 21 1 0#1)), 15⟩,
    ⟨(.both (.slice 24 7 0b1001011#7) (.slice 21 1 0#1)), 16⟩,
    ⟨(.both (.slice 24 7 0b1101011#7) (.slice 21 1 0#1)), 17⟩,
    ⟨(.slice 21 10 0b0001011001#10), 22⟩,
    ⟨(.slice 21 10 0b0101011001#10), 23⟩,
    ⟨(.slice 21 10 0b1001011001#10), 24⟩,
    ⟨(.slice 21 10 0b1101011001#10), 25⟩,
    ⟨(.both (.slice 24 7 0b0001010#7) (.slice 21 1 0#1)), 48⟩,
    ⟨(.both (.slice 24 7 0b1101010#7) (.slice 21 1 0#1)), 49⟩,
    ⟨(.both (.slice 24 7 0b0001010#7) (.slice 21 1 1#1)), 50⟩,
    ⟨(.both (.slice 24 7 0b1101010#7) (.slice 21 1 1#1)), 51⟩,
    ⟨(.both (.slice 24 7 0b1001010#7) (.slice 21 1 1#1)), 52⟩,
    ⟨(.both (.slice 24 7 0b1001010#7) (.slice 21 1 0#1)), 53⟩,
    ⟨(.both (.slice 24 7 0b0101010#7) (.slice 21 1 1#1)), 54⟩,
    ⟨(.both (.slice 24 7 0b0101010#7) (.slice 21 1 0#1)), 55⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b001010#6)), 56⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b001000#6)), 57⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b001001#6)), 58⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b001011#6)), 59⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b110#3)), 60⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b111#3)), 61⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b100#3)), 62⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b101#3)), 64⟩,
    ⟨(.both (.slice 21 10 0b0111010010#10) (.both (.slice 10 2 0b00#2) (.slice 4 1 0#1))), 119⟩,
    ⟨(.both (.slice 21 10 0b1111010010#10) (.both (.slice 10 2 0b00#2) (.slice 4 1 0#1))), 120⟩,
    ⟨(.both (.slice 21 10 0b0111010010#10) (.both (.slice 10 2 0b10#2) (.slice 4 1 0#1))), 121⟩,
    ⟨(.both (.slice 21 10 0b1111010010#10) (.both (.slice 10 2 0b10#2) (.slice 4 1 0#1))), 122⟩,
    ⟨(.slice 10 21 0b101101011000000000101#21), 127⟩,
    ⟨(.slice 10 21 0b101101011000000000100#21), 128⟩,
    ⟨(.slice 10 21 0b101101011000000000111#21), 151⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 12 4 0x4#4)), 185⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 12 4 0x5#4)), 186⟩,
    ⟨(.both (.slice 21 10 0b0011010100#10) (.slice 10 2 0b00#2)), 187⟩,
    ⟨(.both (.slice 21 10 0b0011010100#10) (.slice 10 2 0b01#2)), 188⟩,
    ⟨(.both (.slice 21 10 0b1011010100#10) (.slice 10 2 0b00#2)), 189⟩,
    ⟨(.both (.slice 21 10 0b1011010100#10) (.slice 10 2 0b01#2)), 190⟩,
    ⟨(.slice 10 21 0b101101011000000000110#21), 191⟩,
    ⟨(.both (.slice 21 11 0b10011010110#11) (.slice 10 6 0b000101#6)), 477⟩,
    ⟨(.both (.slice 21 11 0b10011010110#11) (.slice 10 6 0b000100#6)), 482⟩,
    ⟨(.both (.slice 21 10 0b0011011000#10) (.slice 15 1 0#1)), 690⟩,
    ⟨(.both (.slice 21 10 0b0011011000#10) (.slice 15 1 1#1)), 691⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b010#3)), 708⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b011#3)), 709⟩,
    ⟨(.both (.slice 21 11 0b10011010110#11) (.slice 10 6 0b001100#6)), 710⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b000#3)), 711⟩,
    ⟨(.both (.slice 14 18 0b110110101100000100#18) (.slice 10 3 0b001#3)), 713⟩,
    ⟨(.slice 10 21 0b101101011000000000000#21), 719⟩,
    ⟨(.slice 11 20 0xB5801#20), 736⟩,
    ⟨(.slice 10 21 0b101101011000000000001#21), 737⟩,
    ⟨(.slice 10 22 0b1101101011000000000010#22), 738⟩,
    ⟨(.both (.slice 21 11 0b10111010000#11) (.both (.slice 10 5 0b00001#5) (.slice 4 1 0#1))), 742⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b000011#6)), 781⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b000010#6)), 782⟩,
    ⟨(.both (.slice 15 17 0b00111010000000000#17) (.both (.slice 10 4 0x2#4) (.slice 0 5 0b01101#5))), 791⟩,
    ⟨(.both (.slice 21 11 0b10011011001#11) (.slice 15 1 0#1)), 828⟩,
    ⟨(.both (.slice 21 11 0b10011011001#11) (.slice 15 1 1#1)), 829⟩,
    ⟨(.both (.slice 21 11 0b10011011101#11) (.slice 15 1 0#1)), 830⟩,
    ⟨(.both (.slice 21 11 0b10011011101#11) (.slice 15 1 1#1)), 831⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b011000#6)), 833⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b011010#6)), 848⟩,
    ⟨(.both (.slice 21 11 0b10011011010#11) (.slice 10 6 0b011111#6)), 861⟩,
    ⟨(.both (.slice 21 11 0b10011011110#11) (.slice 10 6 0b011111#6)), 862⟩,
    ⟨(.both (.slice 21 11 0b10011010110#11) (.slice 10 6 0b000000#6)), 991⟩,
    ⟨(.both (.slice 21 11 0b10111010110#11) (.slice 10 6 0b000000#6)), 992⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b011001#6)), 1019⟩,
    ⟨(.both (.slice 21 10 0b0011010110#10) (.slice 10 6 0b011011#6)), 1020⟩,
    ⟨(.both (.slice 11 21 0b110110101100000101000#21) (.slice 5 5 0b11111#5)), 1032⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
