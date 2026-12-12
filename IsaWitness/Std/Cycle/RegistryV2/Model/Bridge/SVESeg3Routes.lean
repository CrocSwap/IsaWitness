/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg3Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b01100100111#11) (.both (.slice 12 4 0x6#4) (.slice 10 1 1#1))), 1172⟩,
    ⟨(.both (.slice 21 11 0b01100100011#11) (.slice 10 6 0b100000#6)), 1173⟩,
    ⟨(.both (.slice 21 11 0b01100100011#11) (.slice 10 6 0b010000#6)), 1174⟩,
    ⟨(.both (.slice 21 11 0b01100100001#11) (.slice 10 6 0b100000#6)), 1175⟩,
    ⟨(.both (.slice 21 11 0b01100100001#11) (.slice 10 6 0b010000#6)), 1176⟩,
    ⟨(.slice 13 19 0b0110010110001010101#19), 1177⟩,
    ⟨(.slice 13 19 0b0110010010001010101#19), 1178⟩,
    ⟨(.both (.slice 21 11 0b01100100101#11) (.slice 10 6 0b111001#6)), 1179⟩,
    ⟨(.both (.slice 21 11 0b01100100111#11) (.slice 10 6 0b111001#6)), 1180⟩,
    ⟨(.both (.slice 21 11 0b01100100011#11) (.slice 10 6 0b111001#6)), 1181⟩,
    ⟨(.both (.slice 19 13 0b0110010100011#13) (.slice 13 4 0x5#4)), 1182⟩,
    ⟨(.slice 13 19 0b0110010011001010101#19), 1183⟩,
    ⟨(.slice 13 19 0b0110010010001000101#19), 1184⟩,
    ⟨(.slice 13 19 0b0110010011001011101#19), 1185⟩,
    ⟨(.slice 13 19 0b0110010010001001101#19), 1186⟩,
    ⟨(.slice 13 19 0b0110010100001010101#19), 1187⟩,
    ⟨(.slice 13 19 0b0110010000001010101#19), 1188⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001001#6))), 1189⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010000101#9)), 1190⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010100101#9)), 1191⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010101101#9)), 1192⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010110101#9)), 1193⟩,
    ⟨(.both (.slice 24 8 0x64#8) (.slice 13 9 0b010111101#9)), 1194⟩,
    ⟨(.both (.slice 21 11 0b01100101000#11) (.slice 10 6 0b000000#6)), 1195⟩,
    ⟨(.both (.slice 21 11 0b01100101000#11) (.slice 10 6 0b000010#6)), 1196⟩,
    ⟨(.both (.slice 21 11 0b01100101000#11) (.slice 10 6 0b000001#6)), 1197⟩,
    ⟨(.slice 13 19 0b0110010100000000100#19), 1198⟩,
    ⟨(.slice 13 19 0b0110010100000010100#19), 1199⟩,
    ⟨(.slice 13 19 0b0110010100000001100#19), 1200⟩,
    ⟨(.both (.slice 21 11 0b01100101001#11) (.slice 13 3 0b000#3)), 1201⟩,
    ⟨(.both (.slice 21 11 0b01100101001#11) (.slice 13 3 0b001#3)), 1202⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 1203⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 1204⟩,
    ⟨(.both (.slice 23 9 0b011001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001010#6))), 1205⟩,
    ⟨(.slice 13 19 0b0110010100000100100#19), 1206⟩,
    ⟨(.slice 13 19 0b0110010100000101100#19), 1207⟩,
    ⟨(.slice 13 19 0b0110010100000110100#19), 1208⟩,
    ⟨(.slice 13 19 0b0110010100000111100#19), 1209⟩,
    ⟨(.both (.slice 21 11 0b01100100001#11) (.slice 10 6 0b001001#6)), 1210⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 12 4 0xA#4)), 1211⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 12 4 0xA#4)), 1212⟩,
    ⟨(.both (.slice 23 9 0b000001001#9) (.both (.slice 21 1 1#1) (.slice 12 4 0xA#4))), 1213⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x83#8)), 1214⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x87#8)), 1215⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x8F#8)), 1216⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b110000110#9)), 1217⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b101001110#9)), 1218⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b101000110#9)), 1219⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b101011110#9)), 1220⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b101010110#9)), 1221⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 11 5 0b01010#5)), 1222⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 11 5 0b01010#5)), 1223⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
