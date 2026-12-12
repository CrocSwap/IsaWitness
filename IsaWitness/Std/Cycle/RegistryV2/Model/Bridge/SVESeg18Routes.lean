/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg18Routes : List Route :=
  [ ⟨(.slice 10 22 0b0100010100100011111000#22), 1770⟩,
    ⟨(.both (.slice 21 11 0b01000101001#11) (.slice 10 6 0b111100#6)), 1771⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6))), 1772⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 10 6 0b001110#6)), 1773⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 10 6 0b001110#6)), 1774⟩,
    ⟨(.both (.slice 21 11 0b00000100001#11) (.slice 10 6 0b001111#6)), 1775⟩,
    ⟨(.both (.slice 21 11 0b00000100011#11) (.slice 10 6 0b001111#6)), 1776⟩,
    ⟨(.both (.slice 21 11 0b00000100101#11) (.slice 10 6 0b001111#6)), 1777⟩,
    ⟨(.both (.slice 21 11 0b00000100111#11) (.slice 10 6 0b001111#6)), 1778⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b110100#6))), 1779⟩,
    ⟨(.both (.slice 23 9 0b010001010#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b110101#6))), 1780⟩,
    ⟨(.both (.slice 23 9 0b010001011#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b110100#6))), 1781⟩,
    ⟨(.both (.slice 23 9 0b010001011#9) (.both (.slice 21 1 0#1) (.slice 10 6 0b110101#6))), 1782⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011010#6))), 1783⟩,
    ⟨(.both (.slice 24 8 0x04#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b011011#6))), 1784⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110000#6))), 1785⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b110001#6))), 1786⟩,
    ⟨(.slice 13 19 0b0000010100101110100#19), 1787⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1))))), 1788⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010111#6) (.both (.slice 4 1 1#1) (.slice 0 1 0#1))))), 1789⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010111#6) (.both (.slice 4 1 1#1) (.slice 0 1 1#1))))), 1790⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010101#6) (.both (.slice 4 1 1#1) (.slice 0 1 0#1))))), 1791⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010101#6) (.both (.slice 4 1 1#1) (.slice 0 1 1#1))))), 1792⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010110#6) (.both (.slice 4 1 1#1) (.slice 0 1 1#1))))), 1793⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010110#6) (.both (.slice 4 1 1#1) (.slice 0 1 0#1))))), 1794⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010100#6) (.both (.slice 4 1 1#1) (.slice 0 1 1#1))))), 1795⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 21 1 1#1) (.both (.slice 10 6 0b010100#6) (.both (.slice 4 1 1#1) (.slice 0 1 0#1))))), 1796⟩,
    ⟨(.both (.slice 20 12 0x45B#12) (.both (.slice 10 6 0b001010#6) (.slice 5 1 0#1))), 1797⟩,
    ⟨(.both (.slice 20 12 0x45B#12) (.both (.slice 10 6 0b000010#6) (.slice 5 1 0#1))), 1798⟩,
    ⟨(.both (.slice 20 12 0x45B#12) (.both (.slice 10 6 0b001110#6) (.slice 5 1 0#1))), 1799⟩,
    ⟨(.both (.slice 10 22 0b0100010100110001010000#22) (.slice 5 1 0#1)), 1800⟩,
    ⟨(.both (.slice 10 22 0b0100010100110001010100#22) (.slice 5 1 0#1)), 1801⟩,
    ⟨(.both (.slice 10 22 0b0100010100110001010010#22) (.slice 5 1 0#1)), 1802⟩,
    ⟨(.both (.slice 21 11 0b00000101001#11) (.slice 10 6 0b001001#6)), 1803⟩,
    ⟨(.both (.slice 20 12 0x056#12) (.slice 10 6 0b001001#6)), 1804⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111110#6))), 1805⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001101#6))), 1806⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111010#6))), 1807⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111011#6))), 1808⟩,
    ⟨(.both (.slice 24 8 0x44#8) (.both (.slice 21 1 0#1) (.slice 10 6 0b111000#6))), 1809⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
