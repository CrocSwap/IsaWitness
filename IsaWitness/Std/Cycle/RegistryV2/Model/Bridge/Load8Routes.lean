/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load8Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b11011001111#11) (.slice 10 2 0b01#2)), 983⟩,
    ⟨(.both (.slice 21 11 0b11011001111#11) (.slice 10 2 0b11#2)), 984⟩,
    ⟨(.both (.slice 21 11 0b11011001111#11) (.slice 10 2 0b10#2)), 985⟩,
    ⟨(.both (.slice 21 11 0b11011001011#11) (.slice 10 2 0b01#2)), 986⟩,
    ⟨(.both (.slice 21 11 0b11011001011#11) (.slice 10 2 0b11#2)), 987⟩,
    ⟨(.both (.slice 21 11 0b11011001011#11) (.slice 10 2 0b10#2)), 988⟩,
    ⟨(.slice 10 22 0b1101100100100000000000#22), 989⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6)))), 1000⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6))), 1001⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6))), 1002⟩,
    ⟨(.both (.slice 24 8 0x19#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6))), 1003⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
