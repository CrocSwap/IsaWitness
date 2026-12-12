/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def load2Routes : List Route :=
  [ ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100010000000000#18)), 514⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100110#9) (.slice 12 4 0x0#4))), 515⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 16 14 0b00110000000000#14) (.slice 13 1 1#1))), 516⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100100#9) (.slice 13 1 1#1))), 517⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100000000001000#18)), 518⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100100#9) (.slice 12 4 0x8#4))), 519⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100000000000100#18)), 520⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100100#9) (.slice 12 4 0x4#4))), 521⟩,
    ⟨(.both (.slice 31 1 0#1) (.slice 12 18 0b001100000000000000#18)), 522⟩,
    ⟨(.both (.slice 31 1 0#1) (.both (.slice 21 9 0b001100100#9) (.slice 12 4 0x0#4))), 523⟩,
    ⟨(.slice 10 22 0b1111100000111111110100#22), 524⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6)))), 525⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6))), 526⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000000#6))), 527⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6)))), 528⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 529⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b000100#6))), 530⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6)))), 531⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6))), 532⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6))), 533⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6)))), 534⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6))), 535⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001100#6))), 536⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6)))), 537⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6))), 538⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010000#6))), 539⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b010100#6)))), 540⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010100#6))), 541⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b010100#6))), 542⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6)))), 543⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6))), 544⟩,
    ⟨(.both (.slice 24 8 0x78#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011000#6))), 545⟩,
    ⟨(.both (.slice 31 1 1#1) (.both (.slice 24 6 0b111000#6) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6)))), 546⟩,
    ⟨(.both (.slice 24 8 0x38#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011100#6))), 547⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
