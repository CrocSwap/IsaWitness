/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueDouble

/-! The double that is nearest to a rational number or to an integer, in words of its own: `nearestDouble`, `doubleOfInt`.
Nothing here speaks of the processor. `Nearest` says without any algorithm what "nearest" means; `nearest` computes a number. Rounding is to the nearest double, on
a tie to the one whose last bit is 0; exact zero gives +0. NOT PROVED HERE: that `nearest` fulfils `Nearest`, and that the processor's conversion gives `doubleOfInt`.
This file has only the definitions and the examples in `doubleOfInt_examples`. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
set_option autoImplicit false

/-- A binary format: bits of precision, and the largest exponent. -/
structure BinaryFormat where
  precision : Nat
  emax : Nat
  prec_ok : 2 ≤ precision
  exp_ok : 1 ≤ emax
def BinaryFormat.double : BinaryFormat := ⟨53, 1023, by decide, by decide⟩
def BinaryFormat.base (f : BinaryFormat) : Nat := 2 ^ (f.precision - 1)
/-- The bits of infinity, without the sign: the first pattern that is no finite number. -/
def BinaryFormat.top (f : BinaryFormat) : Nat := (2 * f.emax + 1) * f.base
/-- The smallest number above zero. -/
def BinaryFormat.quantum (f : BinaryFormat) : Rat := ((2 : Rat) ^ (f.emax - 1 + (f.precision - 1)))⁻¹

/-- A number of the format: the sign, and the other bits read as one integer. -/
structure Encoding (f : BinaryFormat) where
  neg : Bool
  code : Nat
  fits : code < f.top + f.base

/-- The size of the number with these bits, counted in steps of `quantum`. At `top` it is the power of two just above the finite numbers. -/
def units (f : BinaryFormat) (c : Nat) : Nat :=
  let e := c / f.base
  let t := c % f.base
  if e = 0 then t else (f.base + t) * 2 ^ (e - 1)
def size (f : BinaryFormat) (c : Nat) : Rat := (units f c : Rat) * f.quantum
def Encoding.value {f : BinaryFormat} (r : Encoding f) : Rat := if r.neg then -size f r.code else size f r.code
def absolute (x : Rat) : Rat := if x < 0 then -x else x
def distance (x y : Rat) : Rat := absolute (x - y)
/-- From this size on, a number is rounded to infinity: the largest finite number plus half a step. -/
def limit (f : BinaryFormat) : Rat := (size f (f.top - 1) + size f f.top) / 2

/-- `r` is the number of the format nearest to `x`: no other is closer, and on a tie the last bit of `r` is 0. From `limit` on, `r` is infinity.
The sign is that of `x`; for `x = 0` this leaves it open. -/
def Nearest (f : BinaryFormat) (x : Rat) (r : Encoding f) : Prop :=
  (x ≠ 0 → r.neg = decide (x < 0)) ∧
  if absolute x < limit f then
    r.code < f.top ∧ ∀ s : Encoding f, s.code < f.top →
      distance x r.value ≤ distance x s.value ∧ (s.value ≠ r.value → distance x r.value = distance x s.value → r.code % 2 = 0)
  else r.code = f.top

/-- Of the two neighbours `i` and `i + 1` of `y`, the upper one is to be taken. -/
def upper (f : BinaryFormat) (y : Rat) (i : Nat) : Prop :=
  size f i + size f (i + 1) < 2 * y ∨ (2 * y = size f i + size f (i + 1) ∧ i % 2 = 1)
instance (f : BinaryFormat) (y : Rat) (i : Nat) : Decidable (upper f y i) := by unfold upper; infer_instance
def closer (f : BinaryFormat) (y : Rat) (i : Nat) : Nat := if upper f y i then i + 1 else i

/-- Meant to compute the number that `Nearest` describes: first the neighbour below, then the choice between the two. -/
def nearest (f : BinaryFormat) (x : Rat) : Encoding f :=
  let y := absolute x
  let n := (y / f.quantum).floor.toNat
  let k := n.log2 - (f.precision - 1)
  let i := k * f.base + n / 2 ^ k
  ⟨decide (x < 0), min (closer f y i) f.top, by have : 0 < f.base := Nat.two_pow_pos _; omega⟩

/-- The 64 bits of the double nearest to `x`. -/
def nearestDouble (x : Rat) : BitVec 64 :=
  BitVec.ofBool (nearest .double x).neg ++ BitVec.ofNat 63 (min (nearest .double x).code 0x7FF0000000000000)
/-- The 64 bits of the double nearest to an integer, as `(double) n` in C. -/
def doubleOfInt (n : Int) : BitVec 64 := nearestDouble (n : Rat)

/-- 0, 1, -1, 3; 2^53; the ties 2^53 + 1 (down) and 2^53 + 3 (up); the smallest and the largest 64-bit integer; one with 18 digits. -/
theorem doubleOfInt_examples :
    doubleOfInt 0 = 0 ∧ doubleOfInt 1 = 0x3ff0000000000000 ∧ doubleOfInt (-1) = 0xbff0000000000000 ∧ doubleOfInt 3 = 0x4008000000000000 ∧
    doubleOfInt 9007199254740992 = 0x4340000000000000 ∧ doubleOfInt 9007199254740993 = 0x4340000000000000 ∧
    doubleOfInt 9007199254740995 = 0x4340000000000002 ∧ doubleOfInt (-9007199254740993) = 0xc340000000000000 ∧
    doubleOfInt (-9223372036854775808) = 0xc3e0000000000000 ∧ doubleOfInt 9223372036854775807 = 0x43e0000000000000 ∧
    doubleOfInt 123456789012345678 = 0x437b69b4ba630f35 := by decide +kernel
end IsaWitness.Release.Export.FpValue
