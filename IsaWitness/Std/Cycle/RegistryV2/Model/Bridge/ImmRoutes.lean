/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def immRoutes : List Route :=
  [ ⟨(.slice 23 8 0x22#8), 18⟩,
    ⟨(.slice 23 8 0x62#8), 19⟩,
    ⟨(.slice 23 8 0xA2#8), 20⟩,
    ⟨(.slice 23 8 0xE2#8), 21⟩,
    ⟨(.both (.slice 22 10 0b1001000110#10) (.slice 14 2 0b00#2)), 26⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 24 5 0b10000#5)), 34⟩,
    ⟨(.both (.slice 31 1 1#1) (.slice 24 5 0b10000#5)), 35⟩,
    ⟨(.slice 23 8 0x24#8), 40⟩,
    ⟨(.slice 23 8 0xE4#8), 41⟩,
    ⟨(.slice 23 8 0xA4#8), 42⟩,
    ⟨(.slice 23 8 0x64#8), 43⟩,
    ⟨(.slice 23 8 0x66#8), 76⟩,
    ⟨(.slice 23 8 0x26#8), 77⟩,
    ⟨(.slice 23 8 0xA6#8), 78⟩,
    ⟨(.both (.slice 23 8 0x27#8) (.slice 21 1 0#1)), 206⟩,
    ⟨(.slice 23 8 0xE5#8), 696⟩,
    ⟨(.slice 23 8 0x25#8), 697⟩,
    ⟨(.slice 23 8 0xA5#8), 698⟩,
    ⟨(.slice 18 13 0b0010001110000#13), 832⟩,
    ⟨(.slice 18 13 0b0010001110010#13), 847⟩,
    ⟨(.both (.slice 22 10 0b1101000110#10) (.slice 14 2 0b00#2)), 990⟩,
    ⟨(.slice 18 13 0b0010001110001#13), 1018⟩,
    ⟨(.slice 18 13 0b0010001110011#13), 1021⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
