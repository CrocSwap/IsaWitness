/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueMulAddWords

/-! Multiply-add rounds once. The first theorems compare that with rounding the product first; the last four each refute a
wrong rule for the bits of the result. They apply with FPCR zero. FPSR may change and these results say nothing
about it. -/
public section
namespace IsaWitness.Release.Export.FpValue

/-- Squaring 1 + 2^(-30) and subtracting 1 + 2^(-29) leaves 2^(-60) only with one rounding. -/
theorem doubleMulAdd_square :
    doubleMulAdd 0xBFF0000000800000 0x3FF0000000400000 0x3FF0000000400000 =
      0x3C30000000000000 ∧
    doubleAdd 0xBFF0000000800000 (doubleMul 0x3FF0000000400000 0x3FF0000000400000) =
      0 := by decide +kernel

/-- Ten times the double nearest to 0.1 exceeds one by 2^(-54). -/
theorem doubleMulAdd_tenth :
    doubleMulAdd 0xBFF0000000000000 0x3FB999999999999A 0x4024000000000000 =
      0x3C90000000000000 := by decide +kernel

/-- One plus twice three gives seven. -/
theorem doubleMulAdd_seven :
    doubleMulAdd 0x3FF0000000000000 0x4000000000000000 0x4008000000000000 =
      0x401C000000000000 := by decide +kernel

/-- Rounding the square of 1 + 2^(-30) before adding loses its lowest term. -/
theorem doubleMulAdd_not_two_roundings :
    ¬ ∀ a n m, doubleMulAdd a n m = doubleAdd a (doubleMul n m) := by
  intro h
  exact (by decide +kernel :
    doubleMulAdd 0xBFF0000000800000 0x3FF0000000400000 0x3FF0000000400000 ≠
      doubleAdd 0xBFF0000000800000 (doubleMul 0x3FF0000000400000 0x3FF0000000400000))
    (h _ _ _)

/-- Infinity times zero discards the payload of a quiet NaN addend. -/
theorem doubleMulAdd_not_always_addend :
    ¬ ∀ a n m, isInf n = true → isDoubleZero m = true → isNaN a = true →
      isSNaN a = false → doubleMulAdd a n m = a := by
  intro h
  have e := h 0x7FF8000000000001 0x7FF0000000000000 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel :
    doubleMulAdd 0x7FF8000000000001 0x7FF0000000000000 0 ≠ 0x7FF8000000000001) e

/-- Cancellation gives positive zero for both operand choices, while negating the result gives negative zero. -/
theorem doubleFNMADD_not_negated_result :
    ¬ ∀ a n m, doubleFNMADD a n m = doubleNeg (doubleFMADD a n m) := by
  intro h
  exact (by decide +kernel :
    doubleFNMADD 0xBFF0000000000000 0x3FF0000000000000 0x3FF0000000000000 ≠
      doubleNeg (doubleFMADD 0xBFF0000000000000 0x3FF0000000000000 0x3FF0000000000000))
    (h _ _ _)

/-- The integer sum is one, but rounding the second input during conversion loses that one. -/
theorem doubleMulAdd_inexact_input :
    (2^53 + 1 : Int) * 1 + (-(2^53)) = 1 ∧
    doubleMulAdd (doubleOfInt (-(2^53))) (doubleOfInt (2^53 + 1)) (doubleOfInt 1) = 0 ∧
    (0 : BitVec 64) ≠ doubleOfInt 1 := by decide +kernel

end IsaWitness.Release.Export.FpValue
end
