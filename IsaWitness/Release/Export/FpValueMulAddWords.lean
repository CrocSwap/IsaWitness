/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueArithmetic

/-! The inputs and result are double bit patterns, with the addend first.
FPCR is zero. FPSR may change and these definitions say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue

/-- Round a + n * m once, to nearest with ties to even.
Take signalling NaNs first, then quiet NaNs, in a, n, m order within each group.
A quiet NaN addend with infinity times zero gives the default NaN.
An exact zero is negative only when both terms are negative zeros. -/
def doubleMulAdd (a n m : BitVec 64) : BitVec 64 :=
  let badProduct := isInf n && isDoubleZero m || isDoubleZero n && isInf m
  let infP := isInf n || isInf m
  let zeroP := isDoubleZero n || isDoubleZero m
  let signP := sign n != sign m
  if isNaN a || isNaN n || isNaN m then
    if isNaN a && !isSNaN a && badProduct then defaultNaN
    else if isSNaN a then quiet a
    else if isSNaN n then quiet n
    else if isSNaN m then quiet m
    else if isNaN a then a
    else if isNaN n then n
    else m
  else if badProduct || (isInf a && infP && sign a != signP) then defaultNaN
  else if isInf a && !sign a || infP && !signP then 0x7FF0000000000000
  else if isInf a && sign a || infP && signP then 0xFFF0000000000000
  else if isDoubleZero a && zeroP && sign a == signP then pack64 (sign a) 0
  else
    let x := toRat a + toRat n * toRat m
    if x = 0 then 0#64 else nearestDouble x

/- Before arithmetic, negA flips a and negN flips n, in that order, even for NaNs and zeros. -/

/-- FMADD computes a + n * m. -/
def doubleFMADD (a n m : BitVec 64) := doubleMulAdd a n m

/-- FMSUB computes a - n * m by negating n. -/
def doubleFMSUB (a n m : BitVec 64) := doubleMulAdd a (doubleNeg n) m

/-- FNMADD computes -a - n * m by negating a and n. -/
def doubleFNMADD (a n m : BitVec 64) := doubleMulAdd (doubleNeg a) (doubleNeg n) m

/-- FNMSUB computes -a + n * m by negating a. -/
def doubleFNMSUB (a n m : BitVec 64) := doubleMulAdd (doubleNeg a) n m

end IsaWitness.Release.Export.FpValue
end
