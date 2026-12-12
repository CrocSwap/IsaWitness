/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg5Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 0#1)))), 1264⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 1#1)))), 1265⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 0#1) (.slice 4 1 0#1)))), 1266⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 0#1) (.slice 4 1 1#1)))), 1267⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 1#1) (.slice 4 1 0#1)))), 1268⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 1#1) (.both (.slice 13 1 1#1) (.slice 4 1 1#1)))), 1269⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1)))), 1270⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 1#1)))), 1271⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 0#1)))), 1272⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 1#1)))), 1273⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 0#1)))), 1274⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 1#1)))), 1275⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1)))), 1276⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b110#3) (.slice 4 1 1#1)))), 1277⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1)))), 1278⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b111#3) (.slice 4 1 1#1)))), 1279⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 0#1)))), 1280⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 1#1)))), 1281⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 0#1)))), 1282⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 1#1)))), 1283⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b101#3) (.slice 4 1 0#1)))), 1284⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b101#3) (.slice 4 1 1#1)))), 1285⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 0#1)))), 1286⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 1#1)))), 1287⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1)))), 1288⟩,
    ⟨(.both (.slice 24 8 0x24#8) (.both (.slice 21 1 0#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 1#1)))), 1289⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1011011000100#13)), 1290⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1011001000100#13)), 1291⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010011000100#13)), 1292⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010001000100#13)), 1293⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010011000110#13)), 1294⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010001000110#13)), 1295⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010111000100#13)), 1296⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
