/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg17Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011000100#9)), 1728⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011001100#9)), 1729⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011010100#9)), 1730⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011011100#9)), 1731⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011110100#9)), 1732⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011111100#9)), 1733⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011100100#9)), 1734⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b011101100#9)), 1735⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111101#6))), 1736⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111100#6))), 1737⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6))), 1738⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000000101#9)), 1739⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000001101#9)), 1740⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 0#1)))), 1741⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b100#3) (.slice 4 1 1#1)))), 1742⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 13 3 0b110#3))), 1743⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6))), 1744⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001100#6) (.slice 4 1 0#1)))), 1745⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b001100#6) (.slice 4 1 1#1)))), 1746⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b101101#6))), 1747⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b101100#6))), 1748⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b101110#6))), 1749⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100100#6))), 1750⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100101#6))), 1751⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 12 4 0x1#4))), 1752⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 12 4 0x4#4)), 1753⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 12 4 0x4#4)), 1754⟩,
    ⟨(.both (.slice 21 11 0b01000101000#11) (.slice 10 6 0b100110#6)), 1755⟩,
    ⟨(.both (.slice 21 11 0b01000101110#11) (.slice 10 6 0b100110#6)), 1756⟩,
    ⟨(.both (.slice 21 11 0b01000101100#11) (.slice 10 6 0b100110#6)), 1757⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111100#6))), 1758⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b111100#6)), 1759⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b111100#6)), 1760⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111010#6))), 1761⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111000#6))), 1762⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111011#6))), 1763⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111001#6))), 1764⟩,
    ⟨(.slice 10 22 0b0100010100100010111001#22), 1765⟩,
    ⟨(.slice 10 22 0b0100010100100010111000#22), 1766⟩,
    ⟨(.slice 5 27 0b010001010010000011100100000#27), 1767⟩,
    ⟨(.slice 5 27 0b010001010010000011100000000#27), 1768⟩,
    ⟨(.both (.slice 21 11 0b01000101001#11) (.slice 10 6 0b111101#6)), 1769⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
