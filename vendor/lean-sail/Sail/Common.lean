module public import Sail.Attr set_option backward.proofsInPublic true @[expose] public section
meta section
/-
This notation, unlike the default `++` notation, in not elaborated as a `binop`,
which leads to Lean inserting bad coercions.
-/
infixl:65 " +++ "  => HAppend.hAppend
end
def String.takeStr (s : String) (n : Nat) : String :=
  s.take n |>.toString

def String.dropStr (s : String) (n : Nat) : String :=
  s.drop n |>.toString

namespace Sail

/-- Convert a Sail integer to a Lean natural only when its value is nonnegative.
    A violated Sail range is reported, never silently clamped to zero. -/
def Int.toNatChecked (n : _root_.Int) : Nat :=
  if 0 ≤ n then n.toNat else panic! "Sail.Int.toNatChecked: negative integer"

@[simp] theorem Int.toNatChecked_of_nonneg (n : _root_.Int) (h : 0 ≤ n) :
    Int.toNatChecked n = n.toNat := by
  simp [Int.toNatChecked, h]

namespace BitVec

abbrev length {w : Nat} (_ : BitVec w) : Nat := w

def toNatInt {w : Nat} (x : BitVec w) : Int :=
  Int.ofNat x.toNat

def signExtend {w : Nat} (x : BitVec w) (w' : Nat) : BitVec w' :=
  x.signExtend w'

def zeroExtend {w : Nat} (x : BitVec w) (w' : Nat) : BitVec w' :=
  x.zeroExtend w'

def truncate {w : Nat} (x : BitVec w) (w' : Nat) : BitVec w' :=
  x.truncate w'

def truncateLsb {w : Nat} (x : BitVec w) (w' : Nat) : BitVec w' :=
  x.extractLsb' (w - w') w'

def extractLsb {w : Nat} (x : BitVec w) (hi lo : Nat) : BitVec (hi - lo + 1) :=
  x.extractLsb hi lo

def updateSubrange' {w : Nat} (x : BitVec w) (start len : Nat) (y : BitVec len) : BitVec w :=
  let mask := ~~~(((BitVec.allOnes len).zeroExtend w) <<< start)
  let y' := ((y.zeroExtend w) <<< start)
  (mask &&& x) ||| y'

def slice {w : Nat} (x : BitVec w) (start len : Nat) : BitVec len :=
  x.extractLsb' start len

def sliceBE {w : Nat} (x : BitVec w) (start len : Nat) : BitVec len :=
  x.extractLsb' (w - start - len) len

def subrangeBE {w : Nat} (x : BitVec w) (lo hi : Nat) : BitVec (hi - lo + 1) :=
  x.extractLsb' (w - hi - 1) _

def updateSubrange {w : Nat} (x : BitVec w) (hi lo : Nat) (y : BitVec (hi - lo + 1)) : BitVec w :=
  updateSubrange' x lo _ y

def updateSubrangeBE {w : Nat} (x : BitVec w) (lo hi : Nat) (y : BitVec (hi - lo + 1)) : BitVec w :=
  updateSubrange' x (w - hi - 1) _ y

/-- L5 / C13: explicit width cast emitted by the generator where Sail's typechecker proved two
widths equal from constraints Lean does not see (e.g. `hi - lo + 1` with variable indices vs `n`).
Identity cast when the widths agree; otherwise it panics (a generator/runtime bug, never a silent
resize -- run executables with `LEAN_ABORT_ON_PANIC=1` to make it fatal). -/
@[inline] def castWidth {n m : Nat} (x : BitVec n) : BitVec m :=
  if h : n = m then h ▸ x else panic! "Sail.BitVec.castWidth: width mismatch"

@[simp] theorem castWidth_eq {n : Nat} (x : BitVec n) : castWidth (m := n) x = x := by
  simp [castWidth]

def replicateBits {w : Nat} (x : BitVec w) (i : Nat) := BitVec.replicate i x

def access {w : Nat} (x : BitVec w) (i : Nat) : BitVec 1 :=
  BitVec.ofBool x[i]!

def accessBE {w : Nat} (x : BitVec w) (i : Nat) : BitVec 1 :=
  BitVec.ofBool x[w - i - 1]!

def addInt {w : Nat} (x : BitVec w) (i : Int) : BitVec w :=
  x + BitVec.ofInt w i

def subInt (x : BitVec w) (i : Int) : BitVec w :=
  x - BitVec.ofInt w i

def countLeadingZeros (x : BitVec w) : Nat := x.clz.toNat

def countTrailingZeros (x : BitVec w) : Nat :=
  countLeadingZeros (x.reverse)

def append' (x : BitVec n) (y : BitVec m) {mn}
    (hmn : mn = n + m := by (conv => rhs; simp); try rfl) : BitVec mn :=
  (x.append y).cast hmn.symm

def update (x : BitVec m) (n : Nat) (b : BitVec 1) := updateSubrange' x n _ b

def updateBE (x : BitVec m) (n : Nat) (b : BitVec 1) := updateSubrange' x (m - n - 1) _ b

def toBin {w : Nat} (x : BitVec w) : String :=
  String.ofList (List.map (fun c => if c then '1' else '0') (List.ofFn (BitVec.getMsb x)))

def toFormatted {w : Nat} (x : BitVec w) : String :=
  if (length x % 4) == 0 then
    s!"0x{String.toUpper (BitVec.toHex x)}"
  else
    s!"0b{BitVec.toBin x}"

def join1 (xs : List (BitVec 1)) : BitVec xs.length :=
  (BitVec.ofBoolListBE (xs.map fun x => x[0])).cast (by simp)

instance (priority := low) : Coe (BitVec (1 * n)) (BitVec n) where
  coe x := x.cast (by simp)

end BitVec

-- These byte conversion functions use little endian vectors.
def vecbytes_to_bitvec (vec : Vector (BitVec 8) n) : BitVec (8 * n) :=
  vec.foldl
    (fun (i, acc) x => (i+1, acc.or ((x.zeroExtend (8*n)).shiftLeft (i*8))) )
    (0, BitVec.zero (8 * n))
  |> Prod.snd
def bitvec_to_vecbytes (bitvec : BitVec (8 * n)) : Vector (BitVec 8) n :=
  Vector.ofFn (fun i => Sail.BitVec.slice bitvec (8 * i) 8)
def vecbool_to_bitvec (vec : Vector Bool n) : BitVec n :=
  vec.foldl
    (fun (i, acc) b => (i+1, acc.or (((BitVec.ofBool b).zeroExtend n).shiftLeft i) ))
    (0, BitVec.zero n)
  |> Prod.snd
def bitvec_to_vecbool (bitvec : BitVec n) : Vector Bool n :=
  Vector.ofFn (fun i => BitVec.getLsb bitvec i)

def charToHex (c : Char) : BitVec 4 :=
  match c.toLower with
  | '0' => 0 | '1' => 1 | '2' => 2 | '3' => 3 | '4' => 4
  | '5' => 5 | '6' => 6 | '7' => 7 | '8' => 8 | '9' => 9
  | 'a' => 10 | 'b' => 11 | 'c' => 12 | 'd' => 13
  | 'e' => 14 | 'f' => 15 | _ => 0

def round4 (n : Nat) := ((n - 1) / 4) * 4 + 4

def parse_hex_bits_digits (n : Nat) (str : String) : BitVec n :=
  let len := str.length
  if h : n < 4 || len = 0 then BitVec.zero n else
    let bv := parse_hex_bits_digits (n-4) (str.take (len-1)).toString
    let c := String.Pos.Raw.get! str ⟨len-1⟩ |> charToHex
    BitVec.append bv c |>.cast (by simp_all)
decreasing_by simp_all <;> omega

def parse_dec_bits (n : Nat) (str : String) : BitVec n :=
  go str.length str
where
  -- TODO: when there are lemmas about `String.take`, replace with WF induction
  go (fuel : Nat) (str : String) :=
    if fuel = 0 then 0 else
      let lsd := String.Pos.Raw.get! str ⟨str.length - 1⟩
      let rest := str.take (str.length - 1)
      (charToHex lsd).setWidth n + 10#n * go (fuel-1) rest.toString

def parse_hex_bits (n : Nat) (str : String) : BitVec n :=
  let bv := parse_hex_bits_digits (round4 n) (str.drop 2).toString
  bv.setWidth n

def valid_hex_bits (n : Nat) (str : String) : Bool :=
  if str.length < 2 then false else
  let str := str.drop 2 |>.toString
  str.all fun x => x.toLower ∈
    ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'] &&
  2 ^ n > (parse_hex_bits_digits (round4 n) str).toNat

def valid_dec_bits (_ : Nat) (str : String) : Bool :=
  str.all fun (x : Char) => x.toLower ∈
    ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

def shift_bits_left (bv : BitVec n) (sh : BitVec m) : BitVec n :=
  bv <<< sh

def shift_bits_right (bv : BitVec n) (sh : BitVec m) : BitVec n :=
  bv >>> sh

def shiftl (bv : BitVec n) (m : Nat) : BitVec n :=
  bv <<< m

def shiftr (bv : BitVec n) (m : Nat) : BitVec n :=
  bv >>> m

def pow2 := (2 ^ ·)

namespace Nat

-- NB: below is taken from Mathlib.Logic.Function.Iterate
/-- Iterate a function. -/
def iterate {α : Sort u} (op : α → α) : Nat → α → α
  | 0, a => a
  | Nat.succ k, a => iterate op k (op a)

def toHex (n : Nat) : String :=
  have nbv : BitVec (Nat.log2 n + 1) := BitVec.ofNat _ n
  "0x" ++ nbv.toHex

def toHexUpper (n : Nat) : String :=
  have nbv : BitVec (Nat.log2 n + 1) := BitVec.ofNat _ n
  "0x" ++ nbv.toHex.toUpper

end Nat

namespace Int

def intAbs (x : Int) : Int := Int.ofNat (Int.natAbs x)

def shiftl (a : Int) (n : Int) : Int :=
  match n with
  | Int.ofNat n => Sail.Nat.iterate (fun x => x * 2) n a
  | Int.negSucc n => Sail.Nat.iterate (fun x => x / 2) (n+1) a

def shiftr (a : Int) (n : Int) : Int :=
  match n with
  | Int.ofNat n => Sail.Nat.iterate (fun x => x / 2) n a
  | Int.negSucc n => Sail.Nat.iterate (fun x => x * 2) (n+1) a


def toHex (i : Int) : String :=
  match i with
  | Int.ofNat n => Nat.toHex n
  | Int.negSucc n => "-" ++ Nat.toHex (n+1)

def toHexUpper (i : Int) : String :=
  match i with
  | Int.ofNat n => Nat.toHexUpper n
  | Int.negSucc n => "-" ++ Nat.toHexUpper (n+1)

end Int

def get_slice_int (len : Nat) (n : Int) (lo : Nat) : BitVec len :=
  BitVec.extractLsb' lo len (BitVec.ofInt (lo + len + 1) n)

/-- Sail `set_slice_int len n lo x`: replace bits `[lo, lo+len)` of the unbounded
two's-complement integer `n` with `x` (sail.c: `mpz_set` then `mpz_setbit`/`mpz_clrbit`
for each slice bit). All other bits of `n`, including its sign extension, are kept.
`(n / 2^lo) % 2^len` is the current field (Int `/` and `%` are Euclidean, i.e. floor for
the positive divisor, which is the two's-complement view for negative `n`). -/
def set_slice_int (len : Nat) (n : Int) (lo : Nat) (x : BitVec len) : Int :=
  n - ((n / 2 ^ lo) % 2 ^ len) * 2 ^ lo + (x.toNat : Int) * 2 ^ lo

def set_slice {n : Nat} (m : Nat) (bv : BitVec n) (start : Nat) (bv' : BitVec m) : BitVec n :=
  BitVec.updateSubrange' bv start m bv'

def String.leadingSpaces (s : String) : Nat :=
  s.length - (s.dropWhile (· = ' ')).positions.length

abbrev Vector.length (_v : Vector α n) : Nat := n

def vectorInit {n : Nat} (a : α) : Vector α n := Vector.replicate n a

def vectorUpdate (v : Vector α m) (n : Nat) (a : α) := v.set! n a

instance : HShiftLeft (BitVec w) Int (BitVec w) where
  hShiftLeft b i :=
    match i with
    | .ofNat n => BitVec.shiftLeft b n
    | .negSucc n => BitVec.ushiftRight b (n + 1)

instance : HShiftRight (BitVec w) Int (BitVec w) where
  hShiftRight b i := b <<< (- i)

inductive Primitive where
  | bool
  | bit
  | int
  | nat
  | string
  | fin (n : Nat)
  | bitvector (n : Nat)

abbrev Primitive.reflect : Primitive → Type
  | bool => Bool
  | bit => BitVec 1
  | int => Int
  | nat => Nat
  | string => String
  | fin n => Fin (n + 1)
  | bitvector n => BitVec n

inductive Error (ue: Type) where
  | Exit
  | Unreachable
  | InfiniteNondeterminisim
  | OutOfMemoryRange (n : Nat)
  | Assertion (s : String)
  /-- Fork: the fuel bounding an unmeasured loop or recursive function (named by `site`) ran out. -/
  | FuelExhausted (site : String)
  /-- Fork (integration): a real operation with no exact result (Isla `RealInexact`): `sqrt_real` of a
  value whose square root the `SailReal` instance cannot represent exactly. Never an approximation. -/
  | RealInexact (op : String)
  | User (e : ue)
open Error

def Error.print : Error UE → String
  | Exit => "Exit"
  | Unreachable => "Unreachable"
  | InfiniteNondeterminisim => "Infinite Nondeterminisim"
  | OutOfMemoryRange n => s!"{n} Out of Memory Range"
  | Assertion s => s!"Assertion failed: {s}"
  | FuelExhausted s => s!"Fuel exhausted: {s}"
  | RealInexact s => s!"Real result not exact: {s}"
  | User _ => "Uncaught user exception"

/- TODO: Use Except type from the lean4 standard library. -/
inductive Result (α : Type) (β : Type) where
  | Ok (_ : α)
  | Err (_ : β)
export Result(Ok Err)

def Result.map (f: α → β) (r : Result α ε) : Result β ε := match r with
| Result.Ok v => Result.Ok (f v)
| Result.Err e => Result.Err e

end Sail
