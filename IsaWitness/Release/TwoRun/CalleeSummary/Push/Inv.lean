/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
public import IsaWitness.Release.Export.KitMem
public import IsaWitness.Release.Export.KitPie
/-!
# `Release.TwoRun.CalleeSummary.Push.Inv`: the push fast path's trajectory (D2309 C1)

The fast path from an entry `Ent` (entry GPRs `g0`, `SP_EL0`, the object's `m_rc`, size and
capacity, and the entry EL0 byte view `V`), step by step (`idx`): the GPRs `gAt`, `SP_EL0`
`spAt`, the PC `pcAt` and the EL0 byte view `viewAt` at the start of trace step `k`.
-/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Release.Export
open IsaWitness.Release.Export.KitMem
set_option autoImplicit false

/-- `lean_byte_array_push`'s entry link address (signer `07fea54d`); at load base `b` the
entry PC is `KitPie.atB b entry` (D2440). -/
abbrev entry : BitVec 64 := 0x2c8614#64

/-- The fast path's entry data. -/
structure Ent where
  /-- The entry GPRs (`X0` the object, `W1` the byte, `X19`, `X29`, `X30` the caller's). -/
  g0 : Vector (BitVec 64) 31
  /-- The entry `SP_EL0`. -/
  sp : BitVec 64
  /-- The object's `m_rc` (`[X0]`), size (`[X0 + 8]`) and capacity (`[X0 + 16]`). -/
  rc : BitVec 32
  n : BitVec 64
  c : BitVec 64
  /-- The entry EL0 byte view. -/
  V : BitVec 64 → Option (BitVec 8)
  /-- The load base (D2440): the code runs at `KitPie.atB b entry`. -/
  b : BitVec 64

namespace Ent
variable (e : Ent)

/-- The object. -/
abbrev a : BitVec 64 := e.g0[0]

/-- The entry PC at the load base. -/
abbrev pc0 : BitVec 64 := KitPie.atB e.b entry

/-- The GPR write of trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 2 => g.setIfInBounds 29 (e.sp - 32#64)
  | 3 => (g.setIfInBounds 8 e.n).setIfInBounds 9 e.c
  | 4 => g.setIfInBounds 19 ((e.g0[1].setWidth 32).setWidth 64)
  | 5 => g.setIfInBounds 8 (e.n + 1#64)
  | 8 => g.setIfInBounds 8 (e.rc.setWidth 64)
  | 11 => g.setIfInBounds 8 e.n
  | 12 => g.setIfInBounds 9 (e.a + e.n)
  | 13 => g.setIfInBounds 8 (e.n + 1#64)
  | 16 => g.setIfInBounds 19 e.g0[19]
  | 17 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k`. -/
def spAt (k : Nat) : BitVec 64 := if 1 ≤ k ∧ k ≤ 17 then e.sp - 32#64 else e.sp

/-- The PC at the start of trace step `k` (the return address after the `ret`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < fastLen then e.pc0 + BitVec.ofNat 64 (4 * idx k) else e.g0[30]

/-- A view with the `n` bytes `f 0, …, f (n-1)` written at `va`. -/
def wr (W : BitVec 64 → Option (BitVec 8)) (va : BitVec 64) (n : Nat) (f : Nat → BitVec 8) :
    BitVec 64 → Option (BitVec 8) :=
  fun x => if (x - va).toNat < n then some (f (x - va).toNat) else W x

/-- Byte `j` of a little-endian value. -/
abbrev le {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

/-- The memory write of trace step `k`. -/
def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0 => wr W (e.sp - 32#64) 16 (le (e.g0[30] ++ e.g0[29]))
  | 1 => wr W (e.sp - 16#64) 8 (le e.g0[19])
  | 14 => wr W (e.a + e.n + 24#64) 1 (le e.g0[1])
  | 15 => wr W (e.a + 8#64) 8 (le (e.n + 1#64))
  | _ => W

/-- The EL0 byte view at the start of trace step `k`. -/
def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

/-- `wr`'s range is the footprint `InFootX va n`. -/
theorem lt_iff_inFoot {va x : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) :
    (x - va).toNat < n ↔ InFootX va n x := by
  constructor
  · intro h
    refine ⟨(x - va).toNat, h, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  · rintro ⟨j, hj, rfl⟩
    have : j < 2 ^ 64 := by omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    omega

end Ent
end IsaWitness.Release.TwoRun.CalleeSummary.Push
