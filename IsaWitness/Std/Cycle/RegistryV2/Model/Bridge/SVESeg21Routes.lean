/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg21Routes : List Route :=
  [ ⟨(.both (.slice 22 10 0b1000010001#10) (.slice 13 3 0b111#3)), 1886⟩,
    ⟨(.both (.slice 22 10 0b1000010011#10) (.slice 13 3 0b100#3)), 1887⟩,
    ⟨(.both (.slice 22 10 0b1000010011#10) (.slice 13 3 0b101#3)), 1888⟩,
    ⟨(.both (.slice 22 10 0b1000010011#10) (.slice 13 3 0b110#3)), 1889⟩,
    ⟨(.both (.slice 22 10 0b1000010011#10) (.slice 13 3 0b111#3)), 1890⟩,
    ⟨(.both (.slice 22 10 0b1000010101#10) (.slice 13 3 0b100#3)), 1891⟩,
    ⟨(.both (.slice 22 10 0b1000010101#10) (.slice 13 3 0b101#3)), 1892⟩,
    ⟨(.both (.slice 22 10 0b1000010101#10) (.slice 13 3 0b110#3)), 1893⟩,
    ⟨(.both (.slice 22 10 0b1000010101#10) (.slice 13 3 0b111#3)), 1894⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.slice 13 3 0b100#3)), 1895⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.slice 13 3 0b101#3)), 1896⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.slice 13 3 0b110#3)), 1897⟩,
    ⟨(.both (.slice 22 10 0b1000010111#10) (.slice 13 3 0b111#3)), 1898⟩,
    ⟨(.both (.slice 21 11 0b10100100000#11) (.slice 13 3 0b010#3)), 1899⟩,
    ⟨(.both (.slice 21 11 0b10100100001#11) (.slice 13 3 0b010#3)), 1900⟩,
    ⟨(.both (.slice 21 11 0b10100100010#11) (.slice 13 3 0b010#3)), 1901⟩,
    ⟨(.both (.slice 21 11 0b10100100011#11) (.slice 13 3 0b010#3)), 1902⟩,
    ⟨(.both (.slice 21 11 0b10100100100#11) (.slice 13 3 0b010#3)), 1903⟩,
    ⟨(.both (.slice 21 11 0b10100100101#11) (.slice 13 3 0b010#3)), 1904⟩,
    ⟨(.both (.slice 21 11 0b10100100110#11) (.slice 13 3 0b010#3)), 1905⟩,
    ⟨(.both (.slice 21 11 0b10100100111#11) (.slice 13 3 0b010#3)), 1906⟩,
    ⟨(.both (.slice 21 11 0b10100101000#11) (.slice 13 3 0b010#3)), 1907⟩,
    ⟨(.both (.slice 21 11 0b10100101001#11) (.slice 13 3 0b010#3)), 1908⟩,
    ⟨(.both (.slice 21 11 0b10100101010#11) (.slice 13 3 0b010#3)), 1909⟩,
    ⟨(.both (.slice 21 11 0b10100101011#11) (.slice 13 3 0b010#3)), 1910⟩,
    ⟨(.both (.slice 21 11 0b10100101100#11) (.slice 13 3 0b010#3)), 1911⟩,
    ⟨(.both (.slice 21 11 0b10100101101#11) (.slice 13 3 0b010#3)), 1912⟩,
    ⟨(.both (.slice 21 11 0b10100101110#11) (.slice 13 3 0b010#3)), 1913⟩,
    ⟨(.both (.slice 21 11 0b10100101111#11) (.slice 13 3 0b010#3)), 1914⟩,
    ⟨(.both (.slice 21 11 0b10100101000#11) (.slice 13 3 0b100#3)), 1915⟩,
    ⟨(.both (.slice 21 11 0b10100101100#11) (.slice 13 3 0b100#3)), 1916⟩,
    ⟨(.both (.slice 21 11 0b10100100000#11) (.slice 13 3 0b011#3)), 1917⟩,
    ⟨(.both (.slice 21 11 0b10100100001#11) (.slice 13 3 0b011#3)), 1918⟩,
    ⟨(.both (.slice 21 11 0b10100100010#11) (.slice 13 3 0b011#3)), 1919⟩,
    ⟨(.both (.slice 21 11 0b10100100011#11) (.slice 13 3 0b011#3)), 1920⟩,
    ⟨(.both (.slice 21 11 0b10100100100#11) (.slice 13 3 0b011#3)), 1921⟩,
    ⟨(.both (.slice 21 11 0b10100100101#11) (.slice 13 3 0b011#3)), 1922⟩,
    ⟨(.both (.slice 21 11 0b10100100110#11) (.slice 13 3 0b011#3)), 1923⟩,
    ⟨(.both (.slice 21 11 0b10100100111#11) (.slice 13 3 0b011#3)), 1924⟩,
    ⟨(.both (.slice 21 11 0b10100101000#11) (.slice 13 3 0b011#3)), 1925⟩,
    ⟨(.both (.slice 21 11 0b10100101001#11) (.slice 13 3 0b011#3)), 1926⟩,
    ⟨(.both (.slice 21 11 0b10100101010#11) (.slice 13 3 0b011#3)), 1927⟩,
    ⟨(.both (.slice 21 11 0b10100101011#11) (.slice 13 3 0b011#3)), 1928⟩,
    ⟨(.both (.slice 21 11 0b10100101100#11) (.slice 13 3 0b011#3)), 1929⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
