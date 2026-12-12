/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg12Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6))), 881⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101100#6)))), 882⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101101#6))), 883⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101101#6)))), 884⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b101101#6))), 885⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101101#6)))), 886⟩,
    ⟨(.both (.slice 24 8 0x5F#8) (.both (.slice 12 4 0xC#4) (.slice 10 1 0#1))), 887⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0xC#4) (.slice 10 1 0#1)))), 888⟩,
    ⟨(.both (.slice 24 8 0x5F#8) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1))), 889⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1)))), 890⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b110100#6))), 891⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b110100#6)))), 892⟩,
    ⟨(.both (.slice 24 8 0x5F#8) (.both (.slice 12 4 0xB#4) (.slice 10 1 0#1))), 893⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0xB#4) (.slice 10 1 0#1)))), 894⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100001#6))), 895⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100001#6)))), 896⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b100011#6))), 897⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 0#1) (.slice 10 6 0b100011#6)))), 898⟩,
    ⟨(.both (.slice 24 8 0x7F#8) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1))), 899⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0xD#4) (.slice 10 1 0#1)))), 900⟩,
    ⟨(.both (.slice 24 8 0x7F#8) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1))), 901⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0xF#4) (.slice 10 1 0#1)))), 902⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010111#6))), 903⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010111#6)))), 904⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010011#6))), 905⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010011#6)))), 906⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010101#6))), 907⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010101#6)))), 908⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010001#6))), 909⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010001#6)))), 910⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010111#6))), 911⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010111#6)))), 912⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
