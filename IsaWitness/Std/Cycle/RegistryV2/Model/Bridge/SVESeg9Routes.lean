/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg9Routes : List Route :=
  [ ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000000#6)), 1423⟩,
    ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000001#6)), 1424⟩,
    ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000010#6)), 1425⟩,
    ⟨(.both (.slice 21 11 0b00000101101#11) (.slice 10 6 0b000011#6)), 1426⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b110000101#9)), 1427⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b110001101#9)), 1428⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101010100#9)), 1429⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101011100#9)), 1430⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101000100#9)), 1431⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101001100#9)), 1432⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100001100#9)), 1433⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101100100#9)), 1434⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101101100#9)), 1435⟩,
    ⟨(.both (.slice 21 11 0b00000101001#11) (.slice 13 3 0b000#3)), 1436⟩,
    ⟨(.both (.slice 21 11 0b00000101011#11) (.slice 13 3 0b000#3)), 1437⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b101000101#9)), 1438⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100000100#9)), 1439⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.both (.slice 21 1 1#1) (.slice 10 6 0b001000#6))), 1440⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0x80E#12)), 1441⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100000101#9)), 1442⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100001101#9)), 1443⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100010100#9)), 1444⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100011100#9)), 1445⟩,
    ⟨(.both (.slice 9 23 0b00000101001100000100000#23) (.slice 4 1 0#1)), 1446⟩,
    ⟨(.both (.slice 9 23 0b00000101001100010100000#23) (.slice 4 1 0#1)), 1447⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100110100#9)), 1448⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100101100#9)), 1449⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 13 9 0b100100100#9)), 1450⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xC8E#12)), 1451⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xCCE#12)), 1452⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xC0E#12)), 1453⟩,
    ⟨(.both (.slice 24 8 0x05#8) (.slice 10 12 0xC4E#12)), 1454⟩,
    ⟨(.slice 0 32 0b00100101001011001001000000000000#32), 1455⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 10 12 0x638#12) (.slice 4 1 0#1))), 1456⟩,
    ⟨(.both (.slice 24 8 0x25#8) (.both (.slice 10 12 0x678#12) (.slice 4 1 0#1))), 1457⟩,
    ⟨(.slice 4 28 0x2518E40#28), 1458⟩,
    ⟨(.slice 4 28 0x2519F00#28), 1459⟩,
    ⟨(.both (.slice 9 23 0b00100101001010001001000#23) (.slice 0 5 0b00000#5)), 1460⟩,
    ⟨(.both (.slice 9 23 0b00100101000110001111000#23) (.slice 4 1 0#1)), 1461⟩,
    ⟨(.both (.slice 9 23 0b00100101010110001111000#23) (.slice 4 1 0#1)), 1462⟩,
    ⟨(.both (.slice 14 18 0b001001010101000011#18) (.both (.slice 9 1 0#1) (.slice 0 5 0b00000#5))), 1463⟩,
    ⟨(.both (.slice 14 18 0b001001010001000001#18) (.slice 9 1 0#1)), 1464⟩,
    ⟨(.both (.slice 14 18 0b001001010101000001#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1))), 1465⟩,
    ⟨(.both (.slice 14 18 0b001001011001000001#18) (.slice 9 1 0#1)), 1466⟩,
    ⟨(.both (.slice 14 18 0b001001011101000001#18) (.both (.slice 9 1 0#1) (.slice 4 1 0#1))), 1467⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1468⟩,
    ⟨(.both (.slice 20 12 0x254#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 0#1)))), 1469⟩,
    ⟨(.both (.slice 20 12 0x250#12) (.both (.slice 14 2 0b01#2) (.both (.slice 9 1 0#1) (.slice 4 1 1#1)))), 1470⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
