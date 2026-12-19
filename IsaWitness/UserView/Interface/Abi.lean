/- SPDX-License-Identifier: Apache-2.0 -/
module
@[expose] public section

/-! EL0 register, memory and permission projections. -/

namespace IsaWitness.Std.UserView.Abi
set_option autoImplicit false

abbrev VA := BitVec 64

/-- What the ABI vocabulary reads of a state. -/
structure View where
  pc : BitVec 64
  /-- SP_EL0. -/
  sp : BitVec 64
  /-- X0..X30. -/
  gpr : Fin 31 → BitVec 64
  /-- The low 128 bits of V0..V31. -/
  vlow : Fin 32 → BitVec 128
  /-- FPCR. -/
  fpcr : BitVec 64
  /-- PSTATE.DIT. -/
  dit : BitVec 1
  /-- PSTATE.SSBS. -/
  ssbs : BitVec 1
  /-- The byte an EL0 data read of `va` returns (none: the read faults). -/
  mem : VA → Option (BitVec 8)
  /-- `va`'s page maps with EL0 read permission. -/
  readable : VA → Bool
  /-- `va`'s page maps with EL0 execute permission. -/
  exec : VA → Bool

/-- D`i`: the low 64 bits of V`i`. -/
def View.d (v : View) (i : Fin 32) : BitVec 64 := (v.vlow i).extractLsb' 0 64

/-- `p + k`, for a byte offset `k`. -/
def addr (p : VA) (k : Nat) : VA := p + BitVec.ofNat 64 k

/-- The little-endian value of the `n` bytes at `p`, when each is EL0-readable. -/
def readLE (v : View) (p : VA) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← v.mem p
    let rest ← readLE v (addr p 1) n
    pure (b.toNat + 256 * rest)

/-- The 64-bit word at `p`. -/
def read64 (v : View) (p : VA) : Option (BitVec 64) :=
  (readLE v p 8).map (BitVec.ofNat 64)

/-- Every byte of `[p, p + n)` is EL0-readable: read permission, and read without fault. -/
def Readable (v : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v.readable (addr p k) = true ∧ (v.mem (addr p k)).isSome = true

/-- Two views read the same bytes on `[p, p + n)`. -/
def MemAgree (v v' : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v'.mem (addr p k) = v.mem (addr p k)

end IsaWitness.Std.UserView.Abi
