/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg15Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 12 4 0x6#4)), 1659⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 12 4 0x3#4))), 1660⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 12 4 0x7#4)), 1661⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 12 4 0x7#4)), 1662⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6))), 1663⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b111110#6))), 1664⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b111110#6)), 1665⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b111110#6)), 1666⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000010#6))), 1667⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000010#6)), 1668⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000010#6)), 1669⟩,
    ⟨(.both (.slice 23 9 0b010001000#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 1670⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.slice 10 6 0b000011#6)), 1671⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.slice 10 6 0b000011#6)), 1672⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xC#4) (.slice 10 1 0#1))), 1673⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xC#4) (.slice 10 1 0#1))), 1674⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xC#4) (.slice 10 1 1#1))), 1675⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xC#4) (.slice 10 1 1#1))), 1676⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1))), 1677⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1))), 1678⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xD#4) (.slice 10 1 1#1))), 1679⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xD#4) (.slice 10 1 1#1))), 1680⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x8#4) (.slice 10 1 0#1))), 1681⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x8#4) (.slice 10 1 0#1))), 1682⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x8#4) (.slice 10 1 1#1))), 1683⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x8#4) (.slice 10 1 1#1))), 1684⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 1685⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x9#4) (.slice 10 1 0#1))), 1686⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0x9#4) (.slice 10 1 1#1))), 1687⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0x9#4) (.slice 10 1 1#1))), 1688⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xA#4) (.slice 10 1 0#1))), 1689⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xA#4) (.slice 10 1 0#1))), 1690⟩,
    ⟨(.both (.slice 21 11 0b01000100101#11) (.both (.slice 12 4 0xA#4) (.slice 10 1 1#1))), 1691⟩,
    ⟨(.both (.slice 21 11 0b01000100111#11) (.both (.slice 12 4 0xA#4) (.slice 10 1 1#1))), 1692⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
