/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg7Routes : List Route :=
  [ ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b111110#6)), 1337⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111111#6)), 1338⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111111#6)), 1339⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111111#6)), 1340⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111111#6)), 1341⟩,
    ⟨(.both (.slice 20 12 0x043#12) (.slice 10 6 0b111110#6)), 1342⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b111110#6)), 1343⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b111110#6)), 1344⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b111110#6)), 1345⟩,
    ⟨(.both (.slice 20 12 0x042#12) (.slice 10 6 0b111000#6)), 1346⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b111000#6)), 1347⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b111000#6)), 1348⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b111000#6)), 1349⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b110001#6)), 1350⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b110001#6)), 1351⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b110001#6)), 1352⟩,
    ⟨(.both (.slice 20 12 0x047#12) (.slice 10 6 0b110000#6)), 1353⟩,
    ⟨(.both (.slice 20 12 0x04B#12) (.slice 10 6 0b110000#6)), 1354⟩,
    ⟨(.both (.slice 20 12 0x04F#12) (.slice 10 6 0b110000#6)), 1355⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b110001#6)), 1356⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b110001#6)), 1357⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b110001#6)), 1358⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b110000#6)), 1359⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b110000#6)), 1360⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b110000#6)), 1361⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b110011#6)), 1362⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b110011#6)), 1363⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b110011#6)), 1364⟩,
    ⟨(.both (.slice 20 12 0x046#12) (.slice 10 6 0b110010#6)), 1365⟩,
    ⟨(.both (.slice 20 12 0x04A#12) (.slice 10 6 0b110010#6)), 1366⟩,
    ⟨(.both (.slice 20 12 0x04E#12) (.slice 10 6 0b110010#6)), 1367⟩,
    ⟨(.both (.slice 23 9 0b001001011#9) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001000#6) (.slice 0 5 0b00000#5)))), 1368⟩,
    ⟨(.both (.slice 23 9 0b001001011#9) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001000#6) (.slice 0 5 0b10000#5)))), 1369⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 13 9 0b111001110#9)), 1370⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b01#2) (.slice 13 3 0b110#3))), 1371⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0xE3#8)), 1372⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b01#2) (.slice 14 2 0b01#2))), 1373⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b01#2) (.slice 14 2 0b00#2))), 1374⟩,
    ⟨(.slice 18 14 0b00000101110000#14), 1375⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010001101#9)), 1376⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010011101#9)), 1377⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010101101#9)), 1378⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
