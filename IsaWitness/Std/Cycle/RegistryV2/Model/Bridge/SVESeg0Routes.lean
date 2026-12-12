/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg0Routes : List Route :=
  [ ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011000100#9) (.slice 6 4 0x0#4))), 1037⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011001100#9) (.slice 6 4 0x0#4))), 1038⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011010100#9) (.slice 6 4 0x0#4))), 1039⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011011100#9) (.slice 6 4 0x0#4))), 1040⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011100100#9) (.slice 6 4 0x0#4))), 1041⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011101100#9) (.slice 6 4 0x0#4))), 1042⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011110100#9) (.slice 6 4 0x0#4))), 1043⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b011111100#9) (.slice 6 4 0x0#4))), 1044⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010000001#9) (.slice 4 1 0#1))), 1045⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010000001#9) (.slice 4 1 1#1))), 1046⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010001001#9) (.slice 4 1 0#1))), 1047⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010001001#9) (.slice 4 1 1#1))), 1048⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010010001#9) (.slice 4 1 0#1))), 1049⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.both (.slice 13 9 0b010011001#9) (.slice 4 1 0#1))), 1050⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b011000001#9)), 1051⟩,
    ⟨(.slice 13 19 0b0110010111011111101#19), 1052⟩,
    ⟨(.slice 13 19 0b0110010111011001101#19), 1053⟩,
    ⟨(.slice 13 19 0b0110010110011101101#19), 1054⟩,
    ⟨(.slice 13 19 0b0110010111011101101#19), 1055⟩,
    ⟨(.slice 13 19 0b0110010111011110101#19), 1056⟩,
    ⟨(.slice 13 19 0b0110010111011000101#19), 1057⟩,
    ⟨(.slice 13 19 0b0110010110011100101#19), 1058⟩,
    ⟨(.slice 13 19 0b0110010111011100101#19), 1059⟩,
    ⟨(.slice 13 19 0b0110010101011010101#19), 1060⟩,
    ⟨(.slice 13 19 0b0110010101011100101#19), 1061⟩,
    ⟨(.slice 13 19 0b0110010101011110101#19), 1062⟩,
    ⟨(.slice 13 19 0b0110010101011011101#19), 1063⟩,
    ⟨(.slice 13 19 0b0110010101011101101#19), 1064⟩,
    ⟨(.slice 13 19 0b0110010101011111101#19), 1065⟩,
    ⟨(.slice 13 19 0b0110010101010010101#19), 1066⟩,
    ⟨(.slice 13 19 0b0110010101010100101#19), 1067⟩,
    ⟨(.slice 13 19 0b0110010101010110101#19), 1068⟩,
    ⟨(.slice 13 19 0b0110010101010011101#19), 1069⟩,
    ⟨(.slice 13 19 0b0110010101010101101#19), 1070⟩,
    ⟨(.slice 13 19 0b0110010101010111101#19), 1071⟩,
    ⟨(.slice 13 19 0b0110010111001010101#19), 1072⟩,
    ⟨(.slice 13 19 0b0110010111001000101#19), 1073⟩,
    ⟨(.slice 13 19 0b0110010111001011101#19), 1074⟩,
    ⟨(.slice 13 19 0b0110010111001001101#19), 1075⟩,
    ⟨(.slice 13 19 0b0110010110001001101#19), 1076⟩,
    ⟨(.slice 13 19 0b0110010110001000101#19), 1077⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 10 12 0x38C#12)), 1078⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 10 12 0x3CC#12)), 1079⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001100101#9)), 1080⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b001101101#9)), 1081⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000100101#9)), 1082⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000111101#9)), 1083⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000010101#9)), 1084⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000000101#9)), 1085⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000001101#9)), 1086⟩,
    ⟨(.both (.slice 24 8 0x65#8) (.slice 13 9 0b000110101#9)), 1087⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
