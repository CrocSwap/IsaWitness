/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueRoundFields

/-! Double arithmetic rounds to nearest with ties to even. Conversion to an integer rounds toward zero.
FPCR is zero. FPSR may change and these results say nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue

/-- The number of a finite double is `val` times 2^(-1074).
For an infinity and for a NaN this number means nothing; the functions below ask for these first. -/
def toRat (a : BitVec 64) : Rat := (val a : Rat) * BinaryFormat.double.quantum

/-- Both signs of infinity have an all-ones exponent and a zero fraction. -/
def isInf (a : BitVec 64) : Bool := expo a == 2047 && frac a == 0

/-- Both signs of zero have magnitude zero. -/
def isDoubleZero (a : BitVec 64) : Bool := decide (mag a = 0)

/-- A NaN signals if the top bit of its fraction is clear. -/
def isSNaN (a : BitVec 64) : Bool := isNaN a && !a.getLsbD 51

/-- Set the quiet bit and preserve the sign and payload. -/
def quiet (a : BitVec 64) : BitVec 64 := a ||| 0x0008000000000000#64

/-- An operation without a result, such as 0/0 or infinity - infinity, gives this quiet NaN. -/
def defaultNaN : BitVec 64 := 0x7FF8000000000000#64

/-- Take signalling NaNs first and make them quiet, preferring the first operand within each class. -/
def selectNaN (a b : BitVec 64) :=
  if isSNaN a then quiet a else if isSNaN b then quiet b else if isNaN a then a else b

/- Equal means the same 64 bits. So -0 and +0 are different here, though C's == calls them equal.
From 2^1024 - 2^970 on in magnitude, the result is an infinity with the sign of the true result.
A result too small for a double becomes zero and keeps the sign of the true result.
For a nonzero result this happens at magnitudes up to and including 2^(-1075). -/

/-- Add exactly and round once. Only two negative zeros sum to negative zero. -/
def doubleAdd (a b : BitVec 64) : BitVec 64 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b && sign a != sign b then defaultNaN
  else if (isInf a && !sign a || isInf b && !sign b) then 0x7FF0000000000000
  else if (isInf a && sign a || isInf b && sign b) then 0xFFF0000000000000
  else
    let x := toRat a + toRat b
    if x = 0 then pack64 (sign a && sign b) 0
    else nearestDouble x

/-- Subtraction preserves the sign of a NaN in the second operand. Only -0 minus +0 gives -0. -/
def doubleSub (a b : BitVec 64) : BitVec 64 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b && sign a == sign b then defaultNaN
  else if (isInf a && !sign a || isInf b && sign b) then 0x7FF0000000000000
  else if (isInf a && sign a || isInf b && !sign b) then 0xFFF0000000000000
  else
    let x := toRat a - toRat b
    if x = 0 then pack64 (sign a && !sign b) 0
    else nearestDouble x

/-- Multiply exactly and round once, combining signs even for zero. -/
def doubleMul (a b : BitVec 64) : BitVec 64 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isDoubleZero b || isDoubleZero a && isInf b then defaultNaN
  else if isInf a || isInf b then pack64 (sign a != sign b) BinaryFormat.double.top
  else if isDoubleZero a || isDoubleZero b then pack64 (sign a != sign b) 0
  else nearestDouble (toRat a * toRat b)

/-- Divide exactly and round once, combining signs even for zero or infinity. -/
def doubleDiv (a b : BitVec 64) : BitVec 64 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b || isDoubleZero a && isDoubleZero b then defaultNaN
  else if isInf a || isDoubleZero b then pack64 (sign a != sign b) BinaryFormat.double.top
  else if isDoubleZero a || isInf b then pack64 (sign a != sign b) 0
  else nearestDouble (toRat a / toRat b)

/-- Discard the fraction by moving a negative noninteger one step up from its floor. -/
def truncateRat (x : Rat) : Int :=
  if x - (x.floor : Rat) ≠ 0 ∧ x.floor < 0 then x.floor + 1 else x.floor

/-- The least integer in the chosen range. -/
def intLower (w : Nat) (u : Bool) : Int := if u then 0 else -(2^(w-1))

/-- The greatest integer in the chosen range. -/
def intUpper (w : Nat) (u : Bool) : Int := (if u then 2^w else 2^(w-1)) - 1

/-- Cut the result to the signed or unsigned range. -/
def clampInt (w : Nat) (u : Bool) (n : Int) := max (intLower w u) (min n (intUpper w u))

/-- Round toward zero and cut to range. A NaN gives zero. An infinity gives the end of the range on its side.
C doesn't say what a conversion out of range gives; this is what the instruction gives. -/
def integerOfDouble (w : Nat) (unsigned : Bool) (a : BitVec 64) : BitVec w :=
  if isNaN a then 0
  else if isInf a then BitVec.ofInt w (if sign a then intLower w unsigned else intUpper w unsigned)
  else BitVec.ofInt w (clampInt w unsigned (truncateRat (toRat a)))

/-- Flip the sign bit, even for a NaN. -/
def doubleNeg (a : BitVec 64) : BitVec 64 := a ^^^ 0x8000000000000000

/-- Clear the sign bit, even for a NaN. -/
def doubleAbs (a : BitVec 64) : BitVec 64 := a &&& 0x7FFFFFFFFFFFFFFF

end IsaWitness.Release.Export.FpValue
end
