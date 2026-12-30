/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueArithmetic

/-! These functions give the bits of scalar C float operations.
Arithmetic rounds to nearest with ties to even. Integer conversion truncates.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false

open FpValue (BinaryFormat nearest truncateRat intLower intUpper clampInt)

/-- A float has 24 bits of precision and largest exponent 127. -/
def _root_.IsaWitness.Release.Export.FpValue.BinaryFormat.single : BinaryFormat :=
  ⟨24, 127, by decide, by decide⟩

/-- Bit 31 gives the sign. -/
def sign (a : BitVec 32) : Bool := a.getLsbD 31

/-- Bits 30 to 23 give the exponent field. -/
def expo (a : BitVec 32) : Nat := (a.extractLsb' 23 8).toNat

/-- Bits 22 to 0 give the fraction field. -/
def frac (a : BitVec 32) : Nat := (a.extractLsb' 0 23).toNat

/-- A NaN has all exponent bits set and a nonzero fraction. -/
def isNaN (a : BitVec 32) : Bool := expo a == 255 && frac a != 0
/-- The magnitude counts steps of 2^(-149), with 2^277 reserved for infinity among ordered values. -/
def mag (a : BitVec 32) : Nat :=
  if expo a = 0 then frac a else (2^23 + frac a) * 2^(expo a - 1)

/-- The signed count treats both zeros as 0 and orders all values except NaNs. -/
def val (a : BitVec 32) : Int := if sign a then -(mag a : Int) else mag a

/-- Attach the sign after capping the code at infinity. -/
def pack32 (neg : Bool) (m : Nat) : BitVec 32 :=
  BitVec.ofBool neg +++ BitVec.ofNat 31 (min m BinaryFormat.single.top)

/-- Round `x` to the nearest float, breaking ties with an even low bit. -/
def nearestFloat (x : Rat) : BitVec 32 :=
  pack32 (nearest .single x).neg (nearest .single x).code
/-- Convert a whole number to float as in `(float) n`. -/
def floatOfInt (n : Int) : BitVec 32 := nearestFloat (n : Rat)

/-- The number of a finite float is `val` times 2^(-149).
The operations below check for infinities and NaNs before using this value. -/
def toRat (a : BitVec 32) : Rat := (val a : Rat) * BinaryFormat.single.quantum

/-- Both signs of infinity have an all-ones exponent and a zero fraction. -/
def isInf (a : BitVec 32) : Bool := expo a == 255 && frac a == 0

/-- Both signs of zero have magnitude zero. -/
def isFloatZero (a : BitVec 32) : Bool := decide (mag a = 0)

/-- A NaN signals if the top bit of its fraction is clear. -/
def isSNaN (a : BitVec 32) : Bool := isNaN a && !a.getLsbD 22

/-- The top bit of the fraction. It is set in a quiet NaN. -/
def quietBit : BitVec 32 := 1#32 <<< 22

/-- Set the quiet bit and preserve the sign and payload. -/
def quiet (a : BitVec 32) : BitVec 32 := a ||| quietBit

/-- An operation without a result, such as 0/0 or infinity - infinity, gives this quiet NaN. -/
def defaultNaN : BitVec 32 := 0x7FC00000#32

/-- Take signalling NaNs first and make them quiet, preferring the first operand within each class. -/
def selectNaN (a b : BitVec 32) :=
  if isSNaN a then quiet a else if isSNaN b then quiet b else if isNaN a then a else b

/- Equal means the same 32 bits. So -0 and +0 are different here, though C's == calls them equal.
From 2^128 - 2^103 on in magnitude, the result is an infinity with the sign of the true result.
A result too small for a float becomes zero and keeps the sign of the true result.
For a nonzero result this happens at magnitudes up to and including 2^(-150). -/

/-- Add exactly and round once. For an exact zero sum the sign is negative only for two negative zeros. -/
def floatAdd (a b : BitVec 32) : BitVec 32 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b && sign a != sign b then defaultNaN
  else if (isInf a && !sign a || isInf b && !sign b) then pack32 false BinaryFormat.single.top
  else if (isInf a && sign a || isInf b && sign b) then pack32 true BinaryFormat.single.top
  else
    let x := toRat a + toRat b
    if x = 0 then pack32 (sign a && sign b) 0
    else nearestFloat x

/-- Subtraction preserves the sign of a NaN in the second operand. Only -0 minus +0 gives -0. -/
def floatSub (a b : BitVec 32) : BitVec 32 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b && sign a == sign b then defaultNaN
  else if (isInf a && !sign a || isInf b && sign b) then pack32 false BinaryFormat.single.top
  else if (isInf a && sign a || isInf b && !sign b) then pack32 true BinaryFormat.single.top
  else
    let x := toRat a - toRat b
    if x = 0 then pack32 (sign a && !sign b) 0
    else nearestFloat x

/-- Multiply exactly and round once, combining signs even for zero. -/
def floatMul (a b : BitVec 32) : BitVec 32 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isFloatZero b || isFloatZero a && isInf b then defaultNaN
  else if isInf a || isInf b then pack32 (sign a != sign b) BinaryFormat.single.top
  else if isFloatZero a || isFloatZero b then pack32 (sign a != sign b) 0
  else nearestFloat (toRat a * toRat b)

/-- Divide exactly and round once, combining signs even for zero or infinity. -/
def floatDiv (a b : BitVec 32) : BitVec 32 :=
  if isNaN a || isNaN b then selectNaN a b
  else if isInf a && isInf b || isFloatZero a && isFloatZero b then defaultNaN
  else if isInf a || isFloatZero b then pack32 (sign a != sign b) BinaryFormat.single.top
  else if isFloatZero a || isInf b then pack32 (sign a != sign b) 0
  else nearestFloat (toRat a / toRat b)

/-- Round toward zero and cut to range. A NaN gives zero. An infinity gives the end of the range on its side.
The instruction specifies the result even outside the range guaranteed by C. -/
def integerOfFloat (w : Nat) (unsigned : Bool) (a : BitVec 32) : BitVec w :=
  if isNaN a then 0
  else if isInf a then BitVec.ofInt w (if sign a then intLower w unsigned else intUpper w unsigned)
  else BitVec.ofInt w (clampInt w unsigned (truncateRat (toRat a)))

/-- Bit 31 alone. -/
def signBit : BitVec 32 := 0x80000000#32

/-- Flip the sign bit, even for a NaN. -/
def floatNeg (a : BitVec 32) : BitVec 32 := a ^^^ signBit

/-- Clear the sign bit, even for a NaN. -/
def floatAbs (a : BitVec 32) : BitVec 32 := a &&& ~~~signBit

/-- FCMP and FCMPE give NZCV bits 1000 for less, 0110 for equal, 0010 for greater and 0011 for unordered.
The two zeros are equal and a NaN makes the comparison unordered. -/
def floatCompareFlags (a b : BitVec 32) : BitVec 4 :=
  if isNaN a || isNaN b then 0b0011#4 else if val a = val b then 0b0110#4 else if val a < val b then 0b1000#4 else 0b0010#4

/-- Widening preserves zero signs and puts the 22 payload bits below the quiet bit. -/
def floatToDouble (a : BitVec 32) : BitVec 64 :=
  if isNaN a then BitVec.ofBool (sign a) +++ 0xFFF#12 +++ (a.extractLsb' 0 22 +++ 0#29)
  else if isInf a then FpValue.pack64 (sign a) BinaryFormat.double.top
  else if isFloatZero a then FpValue.pack64 (sign a) 0
  else FpValue.nearestDouble (toRat a)

/-- Narrowing rounds once, preserves zero signs and keeps the high 22 NaN payload bits. -/
def doubleToFloat (a : BitVec 64) : BitVec 32 :=
  if FpValue.isNaN a then BitVec.ofBool (FpValue.sign a) +++ 0x1FF#9 +++ a.extractLsb' 29 22
  else if FpValue.isInf a then pack32 (FpValue.sign a) BinaryFormat.single.top
  else if FpValue.isDoubleZero a then pack32 (FpValue.sign a) 0
  else nearestFloat (FpValue.toRat a)

end IsaWitness.Release.Export.FpValueSingle
end
