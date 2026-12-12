/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg14Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001010100#9)), 1624⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001011100#9)), 1625⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001100100#9)), 1626⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001101100#9)), 1627⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000110100#9)), 1628⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000111100#9)), 1629⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001110100#9)), 1630⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001111100#9)), 1631⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6))), 1632⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011001#6))), 1633⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6))), 1634⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011101#6))), 1635⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011010#6))), 1636⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011011#6))), 1637⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011110#6))), 1638⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011111#6))), 1639⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b001100#6))), 1640⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b001101#6))), 1641⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b001110#6))), 1642⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b001111#6))), 1643⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000000#6))), 1644⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000001#6))), 1645⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000100#6))), 1646⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000101#6))), 1647⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000010#6))), 1648⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000011#6))), 1649⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000110#6))), 1650⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b000111#6))), 1651⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100000#6))), 1652⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100010#6))), 1653⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100011#6))), 1654⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.slice 11 11 0b00000011011#11)), 1655⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.slice 11 11 0b00000111011#11)), 1656⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 12 4 0x2#4))), 1657⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 12 4 0x6#4)), 1658⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
