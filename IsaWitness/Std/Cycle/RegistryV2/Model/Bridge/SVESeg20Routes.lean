/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg20Routes : List Route :=
  [ ⟨(.both (.slice 23 9 0b100001010#9) (.both (.slice 21 1 0#1) (.slice 13 3 0b011#3))), 1848⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1)))), 1849⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b001#3) (.slice 4 1 0#1)))), 1850⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b010#3) (.slice 4 1 0#1)))), 1851⟩,
    ⟨(.both (.slice 23 9 0b100001000#9) (.both (.slice 21 1 1#1) (.both (.slice 13 3 0b011#3) (.slice 4 1 0#1)))), 1852⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 1853⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b000#3))), 1854⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 1855⟩,
    ⟨(.both (.slice 23 9 0b100001001#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b001#3))), 1856⟩,
    ⟨(.both (.slice 23 9 0b100001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b010#3))), 1857⟩,
    ⟨(.both (.slice 23 9 0b100001010#9) (.both (.slice 21 1 1#1) (.slice 13 3 0b011#3))), 1858⟩,
    ⟨(.both (.slice 22 10 0b1000010110#10) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1))), 1859⟩,
    ⟨(.both (.slice 22 10 0b1000010110#10) (.slice 13 3 0b010#3)), 1860⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.both (.slice 13 3 0b000#3) (.slice 4 1 0#1))), 1861⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.both (.slice 13 3 0b001#3) (.slice 4 1 0#1))), 1862⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.both (.slice 13 3 0b010#3) (.slice 4 1 0#1))), 1863⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.both (.slice 13 3 0b011#3) (.slice 4 1 0#1))), 1864⟩,
    ⟨(.both (.slice 21 11 0b10000100000#11) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1))), 1865⟩,
    ⟨(.both (.slice 21 11 0b10000100100#11) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1))), 1866⟩,
    ⟨(.both (.slice 21 11 0b10000101000#11) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1))), 1867⟩,
    ⟨(.both (.slice 21 11 0b10000101100#11) (.both (.slice 13 3 0b110#3) (.slice 4 1 0#1))), 1868⟩,
    ⟨(.both (.slice 21 11 0b10000100000#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 1869⟩,
    ⟨(.both (.slice 21 11 0b10000100100#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 1870⟩,
    ⟨(.both (.slice 21 11 0b10000101000#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 1871⟩,
    ⟨(.both (.slice 21 11 0b10000101100#11) (.both (.slice 13 3 0b111#3) (.slice 4 1 0#1))), 1872⟩,
    ⟨(.both (.slice 21 11 0b10000100001#11) (.slice 13 3 0b110#3)), 1873⟩,
    ⟨(.both (.slice 21 11 0b10000100001#11) (.slice 13 3 0b100#3)), 1874⟩,
    ⟨(.both (.slice 21 11 0b10000100001#11) (.slice 13 3 0b111#3)), 1875⟩,
    ⟨(.both (.slice 21 11 0b10000100001#11) (.slice 13 3 0b101#3)), 1876⟩,
    ⟨(.both (.slice 21 11 0b10000100101#11) (.slice 13 3 0b110#3)), 1877⟩,
    ⟨(.both (.slice 21 11 0b10000100101#11) (.slice 13 3 0b100#3)), 1878⟩,
    ⟨(.both (.slice 21 11 0b10000100101#11) (.slice 13 3 0b111#3)), 1879⟩,
    ⟨(.both (.slice 21 11 0b10000100101#11) (.slice 13 3 0b101#3)), 1880⟩,
    ⟨(.both (.slice 21 11 0b10000101001#11) (.slice 13 3 0b110#3)), 1881⟩,
    ⟨(.both (.slice 21 11 0b10000101001#11) (.slice 13 3 0b111#3)), 1882⟩,
    ⟨(.both (.slice 22 10 0b1000010001#10) (.slice 13 3 0b100#3)), 1883⟩,
    ⟨(.both (.slice 22 10 0b1000010001#10) (.slice 13 3 0b101#3)), 1884⟩,
    ⟨(.both (.slice 22 10 0b1000010001#10) (.slice 13 3 0b110#3)), 1885⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
