/- SPDX-License-Identifier: Apache-2.0 -/
module


/-! A double as its 64 bits: sign, exponent field, fraction field, and its number as a whole multiple of 2^(-1074), the smallest step between doubles.
So comparisons of doubles become comparisons of integers. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
/-- Sign: bit 63. -/
def sign (a : BitVec 64) : Bool := a.getLsbD 63

/-- Exponent field: bits 62 to 52. -/
def expo (a : BitVec 64) : Nat := (a.extractLsb' 52 11).toNat

/-- Fraction field: bits 51 to 0. -/
def frac (a : BitVec 64) : Nat := (a.extractLsb' 0 52).toNat

/-- NaN: all exponent bits set and a fraction that is not zero. -/
def isNaN (a : BitVec 64) : Bool := expo a == 2047 && frac a != 0
/-- The size, in steps of 2^(-1074). An infinity gets 2^2098, more than every finite number. -/
def mag (a : BitVec 64) : Nat :=
  if expo a = 0 then frac a else (2^52 + frac a) * 2^(expo a - 1)

/-- The number, in steps of 2^(-1074). Both zeros give 0. Without a meaning for a NaN. -/
def val (a : BitVec 64) : Int := if sign a then -(mag a : Int) else mag a

end IsaWitness.Release.Export.FpValue
end
