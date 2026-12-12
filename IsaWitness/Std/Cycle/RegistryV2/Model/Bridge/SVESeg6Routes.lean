/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg6Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010101000100#13)), 1297⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010111000110#13)), 1298⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010101000110#13)), 1299⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1011011000000#13)), 1300⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1011001000000#13)), 1301⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010011000000#13)), 1302⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010001000000#13)), 1303⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010111000000#13)), 1304⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 9 13 0b1010101000000#13)), 1305⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111001#6)), 1306⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111001#6)), 1307⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111001#6)), 1308⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111001#6)), 1309⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111000#6)), 1310⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111000#6)), 1311⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111000#6)), 1312⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111000#6)), 1313⟩,
    ⟨(.both (.slice 20 12 0x042#12) (.slice 10 6 0b111101#6)), 1314⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b111101#6)), 1315⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b111101#6)), 1316⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b111101#6)), 1317⟩,
    ⟨(.both (.slice 20 12 0x042#12) (.slice 10 6 0b111100#6)), 1318⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b111100#6)), 1319⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b111100#6)), 1320⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b111100#6)), 1321⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111101#6)), 1322⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111101#6)), 1323⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111101#6)), 1324⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111101#6)), 1325⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111100#6)), 1326⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111100#6)), 1327⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111100#6)), 1328⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111100#6)), 1329⟩,
    ⟨(.both (.slice 20 12 0x042#12) (.slice 10 6 0b111111#6)), 1330⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b111111#6)), 1331⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b111111#6)), 1332⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b111111#6)), 1333⟩,
    ⟨(.both (.slice 20 12 0x042#12) (.slice 10 6 0b111110#6)), 1334⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b111110#6)), 1335⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b111110#6)), 1336⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
