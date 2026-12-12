/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg13Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011000#6))), 1588⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010001#6))), 1589⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010000#6))), 1590⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010011#6))), 1591⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010010#6))), 1592⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011001#6))), 1593⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011000#6))), 1594⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010101#6))), 1595⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010100#6))), 1596⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010111#6))), 1597⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010110#6))), 1598⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011011#6))), 1599⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011010#6))), 1600⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110001#6))), 1601⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110000#6))), 1602⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110011#6))), 1603⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110010#6))), 1604⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111110#6))), 1605⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111111#6))), 1606⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010001#6))), 1607⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010000#6))), 1608⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010011#6))), 1609⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010010#6))), 1610⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010101#6))), 1611⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010100#6))), 1612⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010111#6))), 1613⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b010110#6))), 1614⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 10 6 0b011001#6)), 1615⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011011#6))), 1616⟩,
    ⟨(.both (.slice 24 8 0x45#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b011010#6))), 1617⟩,
    ⟨(.both (.slice 21 11 0b01000101000#11) (.slice 10 6 0b011011#6)), 1618⟩,
    ⟨(.both (.slice 21 11 0b01000101000#11) (.slice 10 6 0b011010#6)), 1619⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001000100#9)), 1620⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b001001100#9)), 1621⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000010100#9)), 1622⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.slice 13 9 0b000011100#9)), 1623⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
