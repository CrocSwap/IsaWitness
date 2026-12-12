/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg11Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000111#6))), 1512⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000110#6))), 1513⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x97#8)), 1514⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x93#8)), 1515⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x9F#8)), 1516⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 14 8 0x9B#8)), 1517⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b11#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1518⟩,
    ⟨(.both (.slice 20 12 0x254#12) (.both (.slice 14 2 0b11#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1519⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b11#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1520⟩,
    ⟨(.both (.slice 20 12 0x254#12) (.both (.slice 14 2 0b11#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1521⟩,
    ⟨(.both (.slice 14 18 0b001001010001100001#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1))), 1522⟩,
    ⟨(.both (.slice 14 18 0b001001010101100001#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1))), 1523⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xD0E#12)), 1524⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0x90E#12)), 1525⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000000#6))), 1526⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000000#6)), 1527⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000000#6)), 1528⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000001#6))), 1529⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000001#6)), 1530⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000001#6)), 1531⟩,
    ⟨(.both (.slice 21 11 0b01000100100#11) (.slice 10 6 0b011110#6)), 1532⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000110#6)), 1533⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000111#6)), 1534⟩,
    ⟨(.both (.slice 21 11 0b01000100000#11) (.slice 10 6 0b110010#6)), 1535⟩,
    ⟨(.both (.slice 21 11 0b01000100100#11) (.slice 10 6 0b110010#6)), 1536⟩,
    ⟨(.both (.slice 21 11 0b01000100000#11) (.slice 10 6 0b110011#6)), 1537⟩,
    ⟨(.both (.slice 21 11 0b01000100100#11) (.slice 10 6 0b110011#6)), 1538⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001000101#9)), 1539⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001001101#9)), 1540⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6))), 1541⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011101#6))), 1542⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011100#6))), 1543⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011101#6))), 1544⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010001101#9)), 1545⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010101101#9)), 1546⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010100101#9)), 1547⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010111101#9)), 1548⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010110101#9)), 1549⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000100101#9)), 1550⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000101101#9)), 1551⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 1552⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000101#6))), 1553⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
