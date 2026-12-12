/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg1Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000011101#9)), 1088⟩,
    ⟨(.slice 13 19 0b0110010111010101101#19), 1089⟩,
    ⟨(.slice 13 19 0b0110010111010111101#19), 1090⟩,
    ⟨(.slice 13 19 0b0110010110010101101#19), 1091⟩,
    ⟨(.slice 13 19 0b0110010111010001101#19), 1092⟩,
    ⟨(.slice 13 19 0b0110010111010100101#19), 1093⟩,
    ⟨(.slice 13 19 0b0110010111010110101#19), 1094⟩,
    ⟨(.slice 13 19 0b0110010110010100101#19), 1095⟩,
    ⟨(.slice 13 19 0b0110010111010000101#19), 1096⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001000100#9)), 1097⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000000100#9)), 1098⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001101100#9)), 1099⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001100100#9)), 1100⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000100100#9)), 1101⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000101100#9)), 1102⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000110100#9)), 1103⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000111100#9)), 1104⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000010100#9)), 1105⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001010100#9)), 1106⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001001100#9)), 1107⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000001100#9)), 1108⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000011100#9)), 1109⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000000001#9)), 1110⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000100001#9)), 1111⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000101001#9)), 1112⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000110001#9)), 1113⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000111001#9)), 1114⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b110#3) (.slice 4 1 1#1)))), 1115⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b111#3) (.slice 4 1 1#1)))), 1116⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1)))), 1117⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 0#1)))), 1118⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 1#1)))), 1119⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 0#1)))), 1120⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 1#1)))), 1121⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b000#3))), 1122⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b001#3))), 1123⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 1124⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 1125⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b100#3))), 1126⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b101#3))), 1127⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b110#3))), 1128⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b111#3))), 1129⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000000#6))), 1130⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000010#6))), 1131⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
