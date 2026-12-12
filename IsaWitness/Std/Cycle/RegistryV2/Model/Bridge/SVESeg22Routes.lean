/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg22Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b10100101101#11) (.slice 13 3 0b011#3)), 1930⟩,
    ⟨(.both (.slice 21 11 0b10100101110#11) (.slice 13 3 0b011#3)), 1931⟩,
    ⟨(.both (.slice 21 11 0b10100101111#11) (.slice 13 3 0b011#3)), 1932⟩,
    ⟨(.both (.slice 21 11 0b10100100000#11) (.slice 13 3 0b110#3)), 1933⟩,
    ⟨(.both (.slice 21 11 0b10100100100#11) (.slice 13 3 0b110#3)), 1934⟩,
    ⟨(.both (.slice 21 11 0b10100101000#11) (.slice 13 3 0b110#3)), 1935⟩,
    ⟨(.both (.slice 21 11 0b10100101100#11) (.slice 13 3 0b110#3)), 1936⟩,
    ⟨(.both (.slice 21 11 0b10100100001#11) (.slice 13 3 0b110#3)), 1937⟩,
    ⟨(.both (.slice 21 11 0b10100100101#11) (.slice 13 3 0b110#3)), 1938⟩,
    ⟨(.both (.slice 21 11 0b10100101001#11) (.slice 13 3 0b110#3)), 1939⟩,
    ⟨(.both (.slice 21 11 0b10100101101#11) (.slice 13 3 0b110#3)), 1940⟩,
    ⟨(.both (.slice 21 11 0b10100100010#11) (.slice 13 3 0b110#3)), 1941⟩,
    ⟨(.both (.slice 21 11 0b10100100110#11) (.slice 13 3 0b110#3)), 1942⟩,
    ⟨(.both (.slice 21 11 0b10100101010#11) (.slice 13 3 0b110#3)), 1943⟩,
    ⟨(.both (.slice 21 11 0b10100101110#11) (.slice 13 3 0b110#3)), 1944⟩,
    ⟨(.both (.slice 21 11 0b10100100011#11) (.slice 13 3 0b110#3)), 1945⟩,
    ⟨(.both (.slice 21 11 0b10100100111#11) (.slice 13 3 0b110#3)), 1946⟩,
    ⟨(.both (.slice 21 11 0b10100101011#11) (.slice 13 3 0b110#3)), 1947⟩,
    ⟨(.both (.slice 21 11 0b10100101111#11) (.slice 13 3 0b110#3)), 1948⟩,
    ⟨(.both (.slice 21 11 0b10100100101#11) (.slice 13 3 0b100#3)), 1949⟩,
    ⟨(.both (.slice 21 11 0b10100101001#11) (.slice 13 3 0b100#3)), 1950⟩,
    ⟨(.both (.slice 21 11 0b10100101101#11) (.slice 13 3 0b100#3)), 1951⟩,
    ⟨(.both (.slice 21 11 0b10100100000#11) (.slice 13 3 0b000#3)), 1952⟩,
    ⟨(.both (.slice 21 11 0b10100100100#11) (.slice 13 3 0b000#3)), 1953⟩,
    ⟨(.both (.slice 21 11 0b10100101000#11) (.slice 13 3 0b000#3)), 1954⟩,
    ⟨(.both (.slice 21 11 0b10100101100#11) (.slice 13 3 0b000#3)), 1955⟩,
    ⟨(.both (.slice 21 11 0b10100100001#11) (.slice 13 3 0b000#3)), 1956⟩,
    ⟨(.both (.slice 21 11 0b10100100101#11) (.slice 13 3 0b000#3)), 1957⟩,
    ⟨(.both (.slice 21 11 0b10100101001#11) (.slice 13 3 0b000#3)), 1958⟩,
    ⟨(.both (.slice 21 11 0b10100101101#11) (.slice 13 3 0b000#3)), 1959⟩,
    ⟨(.both (.slice 20 12 0xA40#12) (.slice 13 3 0b101#3)), 1960⟩,
    ⟨(.both (.slice 20 12 0xA42#12) (.slice 13 3 0b101#3)), 1961⟩,
    ⟨(.both (.slice 20 12 0xA44#12) (.slice 13 3 0b101#3)), 1962⟩,
    ⟨(.both (.slice 20 12 0xA46#12) (.slice 13 3 0b101#3)), 1963⟩,
    ⟨(.both (.slice 20 12 0xA48#12) (.slice 13 3 0b101#3)), 1964⟩,
    ⟨(.both (.slice 20 12 0xA4A#12) (.slice 13 3 0b101#3)), 1965⟩,
    ⟨(.both (.slice 20 12 0xA4C#12) (.slice 13 3 0b101#3)), 1966⟩,
    ⟨(.both (.slice 20 12 0xA4E#12) (.slice 13 3 0b101#3)), 1967⟩,
    ⟨(.both (.slice 20 12 0xA50#12) (.slice 13 3 0b101#3)), 1968⟩,
    ⟨(.both (.slice 20 12 0xA52#12) (.slice 13 3 0b101#3)), 1969⟩,
    ⟨(.both (.slice 20 12 0xA54#12) (.slice 13 3 0b101#3)), 1970⟩,
    ⟨(.both (.slice 20 12 0xA56#12) (.slice 13 3 0b101#3)), 1971⟩,
    ⟨(.both (.slice 20 12 0xA58#12) (.slice 13 3 0b101#3)), 1972⟩,
    ⟨(.both (.slice 20 12 0xA5A#12) (.slice 13 3 0b101#3)), 1973⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
