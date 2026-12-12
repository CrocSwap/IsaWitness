/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg11Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0xC2A#12))), 842⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0xC6A#12))), 843⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0xC2A#12))), 844⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0xC6A#12))), 845⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6)))), 849⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6)))), 850⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100000#6)))), 851⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b101000#6)))), 852⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0x2#4) (.slice 10 1 0#1)))), 853⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0x6#4) (.slice 10 1 0#1)))), 854⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0x2#4) (.slice 10 1 0#1)))), 855⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0x6#4) (.slice 10 1 0#1)))), 856⟩,
    ⟨(.both (.slice 21 11 0b01001110100#11) (.slice 10 6 0b101001#6)), 857⟩,
    ⟨(.both (.slice 21 11 0b01101110100#11) (.slice 10 6 0b101001#6)), 858⟩,
    ⟨(.both (.slice 21 11 0b01001110100#11) (.slice 10 6 0b101011#6)), 859⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.slice 10 6 0b001011#6))), 860⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b110000#6)))), 863⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b110000#6)))), 864⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0xA#4) (.slice 10 1 0#1)))), 865⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101111#6) (.both (.slice 12 4 0xA#4) (.slice 10 1 0#1)))), 866⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x81E#12)), 867⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x81E#12))), 868⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x81E#12)), 869⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x81E#12))), 870⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 871⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6)))), 872⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6))), 873⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000011#6)))), 874⟩,
    ⟨(.both (.slice 24 8 0x5F#8) (.both (.slice 12 4 0x3#4) (.slice 10 1 0#1))), 875⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0x3#4) (.slice 10 1 0#1)))), 876⟩,
    ⟨(.both (.slice 24 8 0x5F#8) (.both (.slice 12 4 0x7#4) (.slice 10 1 0#1))), 877⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001111#6) (.both (.slice 12 4 0x7#4) (.slice 10 1 0#1)))), 878⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6))), 879⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100100#6)))), 880⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
