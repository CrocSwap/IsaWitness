/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg2Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000001#6))), 1132⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000011#6))), 1133⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000110#6))), 1134⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000111#6))), 1135⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 1136⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 10 12 0x82E#12)), 1137⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 19 3 0b010#3) (.slice 10 6 0b100000#6))), 1138⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.both (.slice 17 5 0b00000#5) (.slice 13 3 0b100#3))), 1139⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.both (.slice 21 1 0#1) (.slice 15 1 0#1))), 1140⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 12 4 0x1#4)), 1141⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 12 4 0x1#4)), 1142⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6))), 1143⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6))), 1144⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000001#6))), 1145⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b001000#6)), 1146⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b000000#6)), 1147⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b000001#6)), 1148⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b001000#6)), 1149⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b000000#6)), 1150⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b000001#6)), 1151⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010000100#9)), 1152⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010100100#9)), 1153⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010110100#9)), 1154⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010101100#9)), 1155⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010111100#9)), 1156⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b100000#6)), 1157⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b100001#6)), 1158⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b101000#6)), 1159⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b101001#6)), 1160⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.both (.slice 12 4 0x4#4) (.slice 10 1 0#1))), 1161⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.both (.slice 12 4 0x4#4) (.slice 10 1 1#1))), 1162⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.both (.slice 12 4 0x6#4) (.slice 10 1 0#1))), 1163⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.both (.slice 12 4 0x6#4) (.slice 10 1 1#1))), 1164⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b100000#6)), 1165⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b100001#6)), 1166⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b101000#6)), 1167⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b101001#6)), 1168⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.both (.slice 12 4 0x4#4) (.slice 10 1 0#1))), 1169⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.both (.slice 12 4 0x4#4) (.slice 10 1 1#1))), 1170⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.both (.slice 12 4 0x6#4) (.slice 10 1 0#1))), 1171⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
