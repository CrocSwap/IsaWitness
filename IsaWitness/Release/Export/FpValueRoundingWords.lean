/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueArithmetic

/-! The whole number to which Arm's five modes round a double, and its bits.
FPCR is zero. FPSR may change and these definitions say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl.Forms.ScalarFP

/-- Start at the floor and use the part above it to decide whether to go up one. -/
def wholeOf (mode : ToFixed.Rounding) (x : Rat) : Int :=
  let n := x.floor
  let d := x - (n : Rat)
  let up : Bool := match mode with
    | .towardNegative => false
    | .towardPositive => d != 0
    | .towardZero => d != 0 && n < 0
    | .tiesEven => d > 1/2 || (d == 1/2 && n % 2 == 1)
    | .tiesAway => d > 1/2 || (d == 1/2 && n ≥ 0)
  if up then n + 1 else n

/-- Quiet a NaN, keep infinity and signed zero, and preserve the input sign when rounding to zero. -/
def doubleToWhole (mode : ToFixed.Rounding) (a : BitVec 64) : BitVec 64 :=
  if isNaN a then quiet a
  else if isInf a then a
  else if isDoubleZero a then a
  else
    let n := wholeOf mode (toRat a)
    if n = 0 then pack64 (sign a) 0 else doubleOfInt n

end IsaWitness.Release.Export.FpValue
end
