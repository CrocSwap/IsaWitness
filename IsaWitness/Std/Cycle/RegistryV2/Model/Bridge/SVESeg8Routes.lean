/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg8Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010000101#9)), 1379⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010010101#9)), 1380⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010100101#9)), 1381⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011010001#9)), 1382⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011001001#9)), 1383⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011000001#9)), 1384⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000000001#9)), 1385⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000001001#9)), 1386⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001001001#9)), 1387⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001000001#9)), 1388⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001011001#9)), 1389⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001010001#9)), 1390⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6))), 1391⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010010#6))), 1392⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010001#6))), 1393⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010011#6))), 1394⟩,
    ⟨(.slice 18 14 0b00000101100000#14), 1395⟩,
    ⟨(.slice 18 14 0b00000101010000#14), 1396⟩,
    ⟨(.slice 18 14 0b00000101000000#14), 1397⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 0#1) (.slice 13 3 0b110#3))), 1398⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 0#1) (.slice 13 3 0b111#3))), 1399⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 1400⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 1401⟩,
    ⟨(.slice 10 22 0b0000010000100000101111#22), 1402⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 17 5 0b01000#5) (.slice 13 3 0b001#3))), 1403⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 14 8 0x82#8) (.slice 9 1 0#1))), 1404⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 9 13 0b1101000100000#13) (.slice 4 1 0#1))), 1405⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0101000#7) (.slice 4 1 0#1)))), 1406⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0101010#7) (.slice 4 1 0#1)))), 1407⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0100100#7) (.slice 4 1 0#1)))), 1408⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0100110#7) (.slice 4 1 0#1)))), 1409⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0100000#7) (.slice 4 1 0#1)))), 1410⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 20 2 0b10#2) (.both (.slice 9 7 0b0100010#7) (.slice 4 1 0#1)))), 1411⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xE0E#12)), 1412⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6))), 1413⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001010#6))), 1414⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6))), 1415⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011101#6))), 1416⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011010#6))), 1417⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011011#6))), 1418⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6))), 1419⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011001#6))), 1420⟩,
    ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000110#6)), 1421⟩,
    ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000111#6)), 1422⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
