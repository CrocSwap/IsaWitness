/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg16Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xB#4) (.slice 10 1 0#1))), 1693⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xB#4) (.slice 10 1 0#1))), 1694⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xB#4) (.slice 10 1 1#1))), 1695⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xB#4) (.slice 10 1 1#1))), 1696⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xE#4) (.slice 10 1 0#1))), 1697⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xE#4) (.slice 10 1 0#1))), 1698⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xE#4) (.slice 10 1 1#1))), 1699⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xE#4) (.slice 10 1 1#1))), 1700⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x2#4) (.slice 10 1 0#1))), 1701⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x2#4) (.slice 10 1 0#1))), 1702⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x2#4) (.slice 10 1 1#1))), 1703⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x2#4) (.slice 10 1 1#1))), 1704⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x3#4) (.slice 10 1 0#1))), 1705⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x3#4) (.slice 10 1 0#1))), 1706⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x3#4) (.slice 10 1 1#1))), 1707⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x3#4) (.slice 10 1 1#1))), 1708⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000010#6))), 1709⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000011#6))), 1710⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111101#6))), 1711⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b111101#6)), 1712⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b111101#6)), 1713⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 1714⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000100#6)), 1715⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000100#6)), 1716⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000101#6))), 1717⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000101#6)), 1718⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000101#6)), 1719⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010000100#9)), 1720⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010010100#9)), 1721⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010110100#9)), 1722⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010100100#9)), 1723⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010001100#9)), 1724⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010011100#9)), 1725⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010111100#9)), 1726⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b010101100#9)), 1727⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
