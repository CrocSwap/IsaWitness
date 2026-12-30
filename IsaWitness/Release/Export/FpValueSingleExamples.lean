/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords

/-! Float arithmetic and the change between float and double, on single values: ties, infinities, NaNs and the least
positive float. The last three theorems each refute a wrong rule. All values, also those that refute, were measured on a
Cortex-X925 too. They apply with FPCR zero. FPSR may change and these results say nothing about it. -/
public section
namespace IsaWitness.Release.Export.FpValueSingle

/-- Rounding, a tie, an invalid addition, a signalling NaN, and a product too small for a float. -/
theorem float_arithmetic :
    floatAdd 0x3DCCCCCD 0x3E4CCCCD = 0x3E99999A ∧
    floatAdd 0x4B800000 0x3F800000 = 0x4B800000 ∧
    floatDiv 0x3F800000 0x40400000 = 0x3EAAAAAB ∧
    floatAdd 0x7F800000 0xFF800000 = 0x7FC00000 ∧
    floatAdd 0x3F800000 0x7F800001 = 0x7FC00001 ∧
    floatMul 0x00000001 0x3F000000 = 0 := by decide +kernel

/-- From double to float: a tie goes to the even neighbour, the next larger double goes up. -/
theorem float_of_double :
    doubleToFloat 0x3FF0000010000000 = 0x3F800000 ∧
    doubleToFloat 0x3FF0000010000001 = 0x3F800001 ∧
    doubleToFloat 0x3690000000000000 = 0 ∧
    doubleToFloat 0x3690000000000001 = 0x00000001 ∧
    doubleToFloat 0xFFF8000020000000 = 0xFFC00001 := by decide +kernel

/-- From float to double: the least positive float, and a signalling NaN that becomes a quiet one. -/
theorem double_of_float :
    floatToDouble 0x00000001 = 0x36A0000000000000 ∧
    floatToDouble 0x7F800001 = 0x7FF8000020000000 := by decide +kernel

/-- Wrong rule: a whole number may take the way through double. It is then rounded twice. -/
theorem not_through_double :
    ¬ ∀ n : Int, floatOfInt n = doubleToFloat (FpValue.doubleOfInt n) := by
  intro h
  exact (by decide +kernel : floatOfInt (2^62 + 2^38 + 1) ≠
    doubleToFloat (FpValue.doubleOfInt (2^62 + 2^38 + 1))) (h _)

/-- Wrong rule: a double comes back unchanged from a float. The double nearest to one tenth does not. -/
theorem not_back_to_double :
    ¬ ∀ x : BitVec 64, floatToDouble (doubleToFloat x) = x := by
  intro h
  exact (by decide +kernel : floatToDouble (doubleToFloat 0x3FB999999999999A) ≠
    0x3FB999999999999A) (h _)

/-- Wrong rule: a signalling NaN stays one when a float becomes a double. -/
theorem not_signalling :
    ¬ ∀ a : BitVec 32, isSNaN a = true → FpValue.isSNaN (floatToDouble a) = true := by
  intro h
  exact (by decide +kernel : FpValue.isSNaN (floatToDouble 0x7F800001) ≠ true)
    (h 0x7F800001 (by decide +kernel))

end IsaWitness.Release.Export.FpValueSingle
