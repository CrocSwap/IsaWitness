/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg4Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6))), 1224⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 10 6 0b001100#6)), 1225⟩,
    ⟨(.both (.slice 21 11 0b00000100111#11) (.slice 10 6 0b001100#6)), 1226⟩,
    ⟨(.both (.slice 21 11 0b00000100101#11) (.slice 10 6 0b001100#6)), 1227⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 10 6 0b001100#6)), 1228⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000001#6))), 1229⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000000000#9)), 1230⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011010000#9)), 1231⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011011000#9)), 1232⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011001000#9)), 1233⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010011100#9)), 1234⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010111100#9)), 1235⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010000000#9)), 1236⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011000000#9)), 1237⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000001000#9)), 1238⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000011000#9)), 1239⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010001100#9)), 1240⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010000100#9)), 1241⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010101100#9)), 1242⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010100100#9)), 1243⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001101000#9)), 1244⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001100000#9)), 1245⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010101000#9)), 1246⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010100000#9)), 1247⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010111000#9)), 1248⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010110000#9)), 1249⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001001000#9)), 1250⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001000000#9)), 1251⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001011000#9)), 1252⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001010000#9)), 1253⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010011000#9)), 1254⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010010000#9)), 1255⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b11#2) (.slice 4 1 0#1))))), 1256⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b11#2) (.slice 4 1 1#1))))), 1257⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b01#2) (.slice 4 1 0#1))))), 1258⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b01#2) (.slice 4 1 1#1))))), 1259⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b10#2) (.slice 4 1 1#1))))), 1260⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b10#2) (.slice 4 1 0#1))))), 1261⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b00#2) (.slice 4 1 1#1))))), 1262⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.both (.slice 10 2 0b00#2) (.slice 4 1 0#1))))), 1263⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
