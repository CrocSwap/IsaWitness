/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueArithmetic

/-! Calculations with doubles include ties, signed zero, overflow, underflow and NaNs. The last five theorems each
refute a wrong claim about the bits of a result. They apply with FPCR zero. FPSR may change and these results say
nothing about it. -/
public section
namespace IsaWitness.Release.Export.FpValue

/-- The first sum adds 0.1 to 0.2. The next two ties round in opposite directions. In the last line a signalling NaN
in the second operand goes before a quiet one in the first. -/
theorem doubleAdd_examples :
    doubleAdd 0x3FB999999999999A 0x3FC999999999999A = 0x3FD3333333333334 ∧
    doubleAdd 0x3FF0000000000000 0x3CA0000000000000 = 0x3FF0000000000000 ∧
    doubleAdd 0x3FF0000000000000 0x3CB8000000000000 = 0x3FF0000000000002 ∧
    doubleAdd 0x8000000000000000 0x8000000000000000 = 0x8000000000000000 ∧
    doubleAdd 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF = 0x7FF0000000000000 ∧
    doubleAdd 0x7FF0000000000001 0x3FF0000000000000 = 0x7FF8000000000001 ∧
    doubleAdd 0x7FF8000000000001 0x7FF0000000000002 = 0x7FF8000000000002 := by decide +kernel

/-- Subtracting a number from itself gives positive zero for one and a new NaN for infinity. -/
theorem doubleSub_examples :
    doubleSub 0x3FF0000000000000 0x3FF0000000000000 = 0 ∧
    doubleSub 0x7FF0000000000000 0x7FF0000000000000 = 0x7FF8000000000000 := by decide +kernel

/-- The least positive double times one half or three halves rounds to an even code. -/
theorem doubleMul_examples :
    doubleMul 0xBFF0000000000000 0 = 0x8000000000000000 ∧
    doubleMul 1 0x3FE0000000000000 = 0 ∧
    doubleMul 1 0x3FF8000000000000 = 2 ∧
    doubleMul 0 0x7FF0000000000000 = 0x7FF8000000000000 := by decide +kernel

/-- One third rounds down, and division by zero can give a NaN or a signed infinity. -/
theorem doubleDiv_examples :
    doubleDiv 0x3FF0000000000000 0x4008000000000000 = 0x3FD5555555555555 ∧
    doubleDiv 0 0 = 0x7FF8000000000000 ∧
    doubleDiv 0x3FF0000000000000 0x8000000000000000 = 0xFFF0000000000000 := by decide +kernel

/-- Convert the largest unsigned 64-bit integer, signed 32-bit minus seven and a tie above 2^53. -/
theorem doubleOfInteger_examples :
    doubleOfInt ((0xFFFFFFFFFFFFFFFF#64).toNat : Int) = 0x43F0000000000000 ∧
    doubleOfInt (0xFFFFFFF9#32).toInt = 0xC01C000000000000 ∧
    doubleOfInt (2^53 + 1) = 0x4340000000000000 := by decide +kernel

/-- Conversion discards a fraction, saturates at either endpoint, also for an infinity, and maps NaN to zero. -/
theorem integerOfDouble_examples :
    integerOfDouble 32 false 0xBFF8000000000000 = 0xFFFFFFFF ∧
    integerOfDouble 32 false 0x41E0000000000000 = 0x7FFFFFFF ∧
    integerOfDouble 32 true 0xBFF0000000000000 = 0 ∧
    integerOfDouble 64 false 0x7FF8000000000000 = 0 ∧
    integerOfDouble 64 true 0x7FF0000000000000 = 0xFFFFFFFFFFFFFFFF := by decide +kernel

/-- Negation preserves a signalling NaN's payload and flips its sign. -/
theorem doubleNeg_examples :
    doubleNeg 0x7FF0000000000001 = 0xFFF0000000000001 := by decide +kernel

/-- Absolute value clears the sign of a negative signalling NaN. -/
theorem doubleAbs_examples :
    doubleAbs 0xFFF0000000000001 = 0x7FF0000000000001 := by decide +kernel

/-- The tie at one plus 2^(-53) does not round away from zero. -/
theorem tie_not_away :
    doubleAdd 0x3FF0000000000000 0x3CA0000000000000 ≠ 0x3FF0000000000001 := by decide +kernel

/-- Two negative zeros do not sum to positive zero. -/
theorem negative_zeros_not_positive :
    doubleAdd 0x8000000000000000 0x8000000000000000 ≠ 0 := by decide +kernel

/-- For two quiet NaNs with distinct payloads the second one loses. -/
theorem quiet_not_second :
    doubleAdd 0x7FF8000000000001 0x7FF8000000000002 ≠ 0x7FF8000000000002 := by decide +kernel

/-- Converting one and a half to a signed integer does not give two. -/
theorem truncation_not_nearest :
    integerOfDouble 32 false 0x3FF8000000000000 ≠ 2 := by decide +kernel

/-- Subtracting one from one does not give negative zero. -/
theorem cancellation_not_negative :
    doubleSub 0x3FF0000000000000 0x3FF0000000000000 ≠ 0x8000000000000000 := by decide +kernel

end IsaWitness.Release.Export.FpValue
end
