/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg19Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111001#6))), 1810⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011110001#9)), 1811⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011101001#9)), 1812⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b011100001#9)), 1813⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b000101001#9)), 1814⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001100001#9)), 1815⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001101001#9)), 1816⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001110001#9)), 1817⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.slice 13 9 0b001111001#9)), 1818⟩,
    ⟨(.slice 9 23 0b00000101001010110011100#23), 1819⟩,
    ⟨(.both (.slice 18 14 0b00000101001011#14) (.slice 9 8 0x9C#8)), 1820⟩,
    ⟨(.both (.slice 19 13 0b0000010101101#13) (.slice 9 8 0x9C#8)), 1821⟩,
    ⟨(.both (.slice 23 9 0b000001011#9) (.both (.slice 19 3 0b101#3) (.slice 9 8 0x9C#8))), 1822⟩,
    ⟨(.both (.slice 10 22 0b0000010100101010001110#22) (.slice 4 1 0#1)), 1823⟩,
    ⟨(.both (.slice 18 14 0b00000101001011#14) (.both (.slice 10 7 0b0001110#7) (.slice 4 1 0#1))), 1824⟩,
    ⟨(.both (.slice 19 13 0b0000010101101#13) (.both (.slice 10 7 0b0001110#7) (.slice 4 1 0#1))), 1825⟩,
    ⟨(.both (.slice 23 9 0b000001011#9) (.both (.slice 19 3 0b101#3) (.both (.slice 10 7 0b0001110#7) (.slice 4 1 0#1)))), 1826⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 10 12 0x81C#12) (.slice 4 1 1#1))), 1827⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 9 13 0b1000000111010#13) (.slice 4 1 1#1))), 1828⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.slice 3 19 0b1000000111100000010#19)), 1829⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 11 11 0b10000010000#11) (.slice 9 1 1#1))), 1830⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b011#3) (.slice 3 2 0b10#2))))), 1831⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b011#3) (.slice 3 2 0b11#2))))), 1832⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b001#3) (.slice 3 2 0b10#2))))), 1833⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b001#3) (.slice 3 2 0b11#2))))), 1834⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b010#3) (.slice 3 2 0b11#2))))), 1835⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b010#3) (.slice 3 2 0b10#2))))), 1836⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b000#3) (.slice 3 2 0b11#2))))), 1837⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 10 3 0b000#3) (.slice 3 2 0b10#2))))), 1838⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 1839⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b000#3))), 1840⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 1841⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b001#3))), 1842⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 1843⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b000#3))), 1844⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 1845⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b001#3))), 1846⟩,
    ⟨(.both (.slice 23 9 0b100001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b010#3))), 1847⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
