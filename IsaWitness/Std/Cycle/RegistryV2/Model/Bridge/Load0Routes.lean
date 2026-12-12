/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load0Routes : List Route :=
  [ ⟨(.both (.slice 31 1 1#1) (.both (.slice 23 7 0b0010001#7) (.both (.slice 21 1 1#1) (.slice 10 5 0b11111#5)))), 113⟩,
    ⟨(.both (.slice 23 9 0b000010001#9) (.both (.slice 21 1 1#1) (.slice 10 5 0b11111#5))), 114⟩,
    ⟨(.both (.slice 23 9 0b010010001#9) (.both (.slice 21 1 1#1) (.slice 10 5 0b11111#5))), 115⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0010000#7) (.both (.slice 21 1 1#1) (.slice 10 5 0b11111#5)))), 116⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b000001#6))), 153⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b110001#6))), 154⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100001#6))), 155⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b001001#6))), 156⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b111001#6))), 157⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b101001#6))), 158⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b011001#6))), 159⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b001101#6))), 160⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b111101#6))), 161⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b101101#6))), 162⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b011101#6))), 163⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b010001#6))), 164⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b000101#6))), 165⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b110101#6))), 166⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100101#6))), 167⟩,
    ⟨(.both (.slice 24 6 0b011101#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b010101#6))), 168⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b000001#6))), 169⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b110001#6))), 170⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100001#6))), 171⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b001001#6))), 172⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b111001#6))), 173⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b101001#6))), 174⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b011001#6))), 175⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b001101#6))), 176⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b111101#6))), 177⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b101101#6))), 178⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b011101#6))), 179⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b010001#6))), 180⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b000101#6))), 181⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b110101#6))), 182⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100101#6))), 183⟩,
    ⟨(.both (.slice 24 6 0b011001#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b010101#6))), 184⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
