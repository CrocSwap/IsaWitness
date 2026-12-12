/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg10Routes : List Route :=
  [ ⟨(.both (.slice 20 12 0x254#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1471⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 0#1)))), 1472⟩,
    ⟨(.both (.slice 20 12 0x254#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 0#1)))), 1473⟩,
    ⟨(.both (.slice 20 12 0x258#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 1#1)))), 1474⟩,
    ⟨(.both (.slice 20 12 0x25C#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 1#1)))), 1475⟩,
    ⟨(.both (.slice 20 12 0x258#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 0#1)))), 1476⟩,
    ⟨(.both (.slice 20 12 0x25C#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 0#1)))), 1477⟩,
    ⟨(.both (.slice 20 12 0x258#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1478⟩,
    ⟨(.both (.slice 20 12 0x25C#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1479⟩,
    ⟨(.both (.slice 20 12 0x258#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1480⟩,
    ⟨(.both (.slice 20 12 0x25C#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1481⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 1#1) (.slice 4 1 1#1)))), 1482⟩,
    ⟨(.both (.slice 9 23 0b00100101010110001100000#23) (.slice 4 1 0#1)), 1483⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 9 13 0b0110011100010#13) (.slice 4 1 0#1))), 1484⟩,
    ⟨(.slice 11 21 0b000001001011111101010#21), 1485⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 14 2 0b11#2))), 1486⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100111#6))), 1487⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100101#6))), 1488⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 1489⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000100100#9)), 1490⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000011100#9)), 1491⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000001100#9)), 1492⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000000100#9)), 1493⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100011#6))), 1494⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100001#6))), 1495⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6))), 1496⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011011100#9)), 1497⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011001100#9)), 1498⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011000100#9)), 1499⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010110101#9)), 1500⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011000101#9)), 1501⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011001101#9)), 1502⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011011101#9)), 1503⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011010101#9)), 1504⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011100101#9)), 1505⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011101101#9)), 1506⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b010111101#9)), 1507⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011110101#9)), 1508⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100111100#9)), 1509⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000101#6))), 1510⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 1511⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
