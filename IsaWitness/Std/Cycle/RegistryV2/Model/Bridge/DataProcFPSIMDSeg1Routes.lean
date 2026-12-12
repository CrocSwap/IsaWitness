/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def dataProcFPSIMDSeg1Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x812#12))), 125⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x812#12))), 126⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x826#12)), 129⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x826#12))), 130⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x822#12)), 131⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x822#12))), 132⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x822#12)), 133⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x822#12))), 134⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.slice 10 12 0x826#12)), 135⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.slice 10 12 0x826#12))), 136⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100011#6))), 137⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100011#6)))), 138⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b100011#6))), 139⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b100011#6)))), 140⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001111#6))), 141⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001111#6)))), 142⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6))), 143⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6)))), 144⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6))), 145⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6)))), 146⟩,
    ⟨(.both (.slice 24 8 0x7E#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001111#6))), 147⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b101110#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001111#6)))), 148⟩,
    ⟨(.both (.slice 24 8 0x5E#8) (.slice 10 12 0x82A#12)), 149⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x82A#12))), 150⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 24 6 0b001110#6) (.slice 10 12 0x816#12))), 152⟩,
    ⟨(.both (.slice 21 11 0b01011110000#11) (.slice 10 6 0b000001#6)), 199⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.slice 10 6 0b000001#6))), 200⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001110000#9) (.slice 10 6 0b000011#6))), 201⟩,
    ⟨(.both (.slice 21 11 0b11001110000#11) (.slice 15 1 0#1)), 202⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110000#9) (.both (.slice 15 1 0#1) (.slice 10 1 0#1)))), 205⟩,
    ⟨(.both (.slice 21 11 0b01111110110#11) (.slice 10 6 0b000101#6)), 207⟩,
    ⟨(.both (.slice 23 9 0b011111101#9) (.both (.slice 21 1 1#1) (.slice 10 6 0b110101#6))), 208⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b101110110#9) (.slice 10 6 0b000101#6))), 209⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b1011101#7) (.both (.slice 21 1 1#1) (.slice 10 6 0b110101#6)))), 210⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x830#12)), 211⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x810#12)), 212⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x850#12)), 213⟩,
    ⟨(.both (.slice 24 8 0x1E#8) (.slice 10 12 0x870#12)), 214⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0x3BE3E#20)), 215⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 23 7 0b0011101#7) (.slice 10 12 0x83E#12))), 216⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 10 20 0xBBE3E#20)), 217⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
