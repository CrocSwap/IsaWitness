/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg12Routes : List Route :=
  [ ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000110#6))), 1554⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000111#6))), 1555⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6))), 1556⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001001#6))), 1557⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6))), 1558⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6))), 1559⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001010#6))), 1560⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001011#6))), 1561⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001110#6))), 1562⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b001111#6))), 1563⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6))), 1564⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000001#6))), 1565⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 1566⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 1567⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001100100#9)), 1568⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001101100#9)), 1569⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000110100#9)), 1570⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000111100#9)), 1571⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001111100#9)), 1572⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b101000#6))), 1573⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b101001#6))), 1574⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b101010#6))), 1575⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b101011#6))), 1576⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010000#9))), 1577⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010010#9))), 1578⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010100#9))), 1579⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010001#9))), 1580⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010011#9))), 1581⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 1#1) (.slice 10 9 0b000010101#9))), 1582⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011101#6))), 1583⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011100#6))), 1584⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011111#6))), 1585⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011110#6))), 1586⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011001#6))), 1587⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
