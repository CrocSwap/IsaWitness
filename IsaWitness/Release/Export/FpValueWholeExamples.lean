/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueRoundingWords

/-! Rounding to a whole number in Arm's five modes: ties, signed zeros, infinities and NaNs. The last four theorems each
refute a wrong rule for the bits of the result. They apply with FPCR zero. FPSR may change and these results say
nothing about it. -/
public section
namespace IsaWitness.Release.Export.FpValue

/-- At 2.5 the even neighbour lies below the tie. -/
theorem whole_two_half :
    doubleToWhole .towardNegative 0x4004000000000000 = 0x4000000000000000 ∧
    doubleToWhole .towardPositive 0x4004000000000000 = 0x4008000000000000 ∧
    doubleToWhole .towardZero 0x4004000000000000 = 0x4000000000000000 ∧
    doubleToWhole .tiesEven 0x4004000000000000 = 0x4000000000000000 ∧
    doubleToWhole .tiesAway 0x4004000000000000 = 0x4008000000000000 := by decide +kernel

/-- At 3.5 the even neighbour lies above the tie. -/
theorem whole_three_half :
    doubleToWhole .towardNegative 0x400C000000000000 = 0x4008000000000000 ∧
    doubleToWhole .towardPositive 0x400C000000000000 = 0x4010000000000000 ∧
    doubleToWhole .towardZero 0x400C000000000000 = 0x4008000000000000 ∧
    doubleToWhole .tiesEven 0x400C000000000000 = 0x4010000000000000 ∧
    doubleToWhole .tiesAway 0x400C000000000000 = 0x4010000000000000 := by decide +kernel

/-- Both nearest modes send minus one and a half to minus two. -/
theorem whole_negative_one_half :
    doubleToWhole .towardNegative 0xBFF8000000000000 = 0xC000000000000000 ∧
    doubleToWhole .towardPositive 0xBFF8000000000000 = 0xBFF0000000000000 ∧
    doubleToWhole .towardZero 0xBFF8000000000000 = 0xBFF0000000000000 ∧
    doubleToWhole .tiesEven 0xBFF8000000000000 = 0xC000000000000000 ∧
    doubleToWhole .tiesAway 0xBFF8000000000000 = 0xC000000000000000 := by decide +kernel

/-- At minus one half all three zero results have the sign bit set. -/
theorem whole_negative_half :
    doubleToWhole .towardNegative 0xBFE0000000000000 = 0xBFF0000000000000 ∧
    doubleToWhole .towardPositive 0xBFE0000000000000 = 0x8000000000000000 ∧
    doubleToWhole .towardZero 0xBFE0000000000000 = 0x8000000000000000 ∧
    doubleToWhole .tiesEven 0xBFE0000000000000 = 0x8000000000000000 ∧
    doubleToWhole .tiesAway 0xBFE0000000000000 = 0xBFF0000000000000 := by decide +kernel

/-- Only the ceiling rises to one just below one half. -/
theorem whole_below_half :
    doubleToWhole .towardNegative 0x3FDFFFFFFFFFFFFF = 0x0000000000000000 ∧
    doubleToWhole .towardPositive 0x3FDFFFFFFFFFFFFF = 0x3FF0000000000000 ∧
    doubleToWhole .towardZero 0x3FDFFFFFFFFFFFFF = 0x0000000000000000 ∧
    doubleToWhole .tiesEven 0x3FDFFFFFFFFFFFFF = 0x0000000000000000 ∧
    doubleToWhole .tiesAway 0x3FDFFFFFFFFFFFFF = 0x0000000000000000 := by decide +kernel

/-- Two above 2^52 needs no rounding. -/
theorem whole_large :
    doubleToWhole .towardNegative 0x4330000000000002 = 0x4330000000000002 ∧
    doubleToWhole .towardPositive 0x4330000000000002 = 0x4330000000000002 ∧
    doubleToWhole .towardZero 0x4330000000000002 = 0x4330000000000002 ∧
    doubleToWhole .tiesEven 0x4330000000000002 = 0x4330000000000002 ∧
    doubleToWhole .tiesAway 0x4330000000000002 = 0x4330000000000002 := by decide +kernel

/-- Positive infinity keeps its encoding. -/
theorem whole_infinity :
    doubleToWhole .towardNegative 0x7FF0000000000000 = 0x7FF0000000000000 ∧
    doubleToWhole .towardPositive 0x7FF0000000000000 = 0x7FF0000000000000 ∧
    doubleToWhole .towardZero 0x7FF0000000000000 = 0x7FF0000000000000 ∧
    doubleToWhole .tiesEven 0x7FF0000000000000 = 0x7FF0000000000000 ∧
    doubleToWhole .tiesAway 0x7FF0000000000000 = 0x7FF0000000000000 := by decide +kernel

/-- Minus zero stays minus zero. -/
theorem whole_minus_zero :
    doubleToWhole .towardNegative 0x8000000000000000 = 0x8000000000000000 ∧
    doubleToWhole .towardPositive 0x8000000000000000 = 0x8000000000000000 ∧
    doubleToWhole .towardZero 0x8000000000000000 = 0x8000000000000000 ∧
    doubleToWhole .tiesEven 0x8000000000000000 = 0x8000000000000000 ∧
    doubleToWhole .tiesAway 0x8000000000000000 = 0x8000000000000000 := by decide +kernel

/-- Negative infinity keeps its encoding. -/
theorem whole_minus_infinity :
    doubleToWhole .towardNegative 0xFFF0000000000000 = 0xFFF0000000000000 ∧
    doubleToWhole .towardPositive 0xFFF0000000000000 = 0xFFF0000000000000 ∧
    doubleToWhole .towardZero 0xFFF0000000000000 = 0xFFF0000000000000 ∧
    doubleToWhole .tiesEven 0xFFF0000000000000 = 0xFFF0000000000000 ∧
    doubleToWhole .tiesAway 0xFFF0000000000000 = 0xFFF0000000000000 := by decide +kernel

/-- A quiet NaN keeps its sign and payload. -/
theorem whole_quiet_nan :
    doubleToWhole .towardNegative 0xFFF8000000000123 = 0xFFF8000000000123 ∧
    doubleToWhole .towardPositive 0xFFF8000000000123 = 0xFFF8000000000123 ∧
    doubleToWhole .towardZero 0xFFF8000000000123 = 0xFFF8000000000123 ∧
    doubleToWhole .tiesEven 0xFFF8000000000123 = 0xFFF8000000000123 ∧
    doubleToWhole .tiesAway 0xFFF8000000000123 = 0xFFF8000000000123 := by decide +kernel

/-- A signalling NaN gets the quiet bit and keeps the rest. -/
theorem whole_signalling_nan :
    doubleToWhole .towardNegative 0x7FF0000000000123 = 0x7FF8000000000123 ∧
    doubleToWhole .towardPositive 0x7FF0000000000123 = 0x7FF8000000000123 ∧
    doubleToWhole .towardZero 0x7FF0000000000123 = 0x7FF8000000000123 ∧
    doubleToWhole .tiesEven 0x7FF0000000000123 = 0x7FF8000000000123 ∧
    doubleToWhole .tiesAway 0x7FF0000000000123 = 0x7FF8000000000123 := by decide +kernel

/-- At 2.5 the two rules for ties disagree. -/
theorem whole_distinct_ties :
    doubleToWhole .tiesAway 0x4004000000000000 ≠
    doubleToWhole .tiesEven 0x4004000000000000 := by decide +kernel

/-- Truncating minus one half gives a different encoding from positive zero. -/
theorem whole_trunc_negative_half :
    doubleToWhole .towardZero 0xBFE0000000000000 ≠ 0#64 := by decide +kernel

/-- Minus one quarter lies strictly between minus one and zero and its ceiling differs from positive zero. -/
theorem whole_ceil_negative_quarter :
    (-1 : Rat) < toRat 0xBFD0000000000000 ∧ toRat 0xBFD0000000000000 < 0 ∧
    doubleToWhole .towardPositive 0xBFD0000000000000 ≠ 0#64 := by decide +kernel

/-- A signalling NaN with payload one changes when rounded to the nearest even integer at ties. -/
theorem whole_signalling_changes :
    isSNaN 0x7FF0000000000001 = true ∧
    doubleToWhole .tiesEven 0x7FF0000000000001 ≠ 0x7FF0000000000001 := by decide +kernel

end IsaWitness.Release.Export.FpValue
end
