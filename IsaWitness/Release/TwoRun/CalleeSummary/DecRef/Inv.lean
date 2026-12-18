/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Inv
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Inv`: the Local fast path's trajectory (D2309 C3)

The Local path from an entry `Ent` (the load base `b`, entry GPRs `g0`, `SP_EL0`, the header's
`m_rc` word `rc` and upper word `hi`, the page-map reads `l1`/`l2`/`pg`, the page's owner word
`own`, `TPIDR_EL0` `tls`, the local free head `head`, the `used` word, and the entry EL0 byte
view `V`), step by step (`idx`): the GPRs `gAt`, `SP_EL0` `spAt`, the PC `pcAt` and the EL0 byte
view `viewAt` at the start of trace step `k`.

Steps (objdump of `07fea54d`): 0-4 prologue (`stp` x4, `mov x29, sp`); 5-7 `m_rc` load and
`b.eq`; 8-16 `x19 := 0`, the header's upper word, tag and field-count tests, `cbz w22`; 17
`bl mi_free`; 18-38 `mi_free`: map chain (18-26), owner vs `tpidr_el0` (27-30), push onto the
local free list and `used - 1` (31-37), `ret`; 39-40 `x0 := x19 = 0`, `cbz x19`; 41-45 epilogue
and `ret`.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
set_option autoImplicit false

/-- `lean_dec_ref_cold`'s entry, as a link address (signer `07fea54d`); at run time the PC is
`b + entry` for the load base `b` (Doug D2440). -/
abbrev entry : BitVec 64 := 0x2bfea4#64

/-- The return address `bl mi_free` leaves (word 67), as a link address. -/
abbrev retMf : BitVec 64 := entry + BitVec.ofNat 64 (4 * 67)

/-- The Local path's entry data. -/
structure Ent where
  /-- The load base (4K-aligned; `0` for link addresses, Doug D2440). -/
  b : BitVec 64
  /-- The entry GPRs (`X0` the object; `X19`-`X24`, `X29`, `X30` the caller's). -/
  g0 : Vector (BitVec 64) 31
  /-- The entry `SP_EL0`. -/
  sp : BitVec 64
  /-- The header's `m_rc` word (`[X0]`) and upper word (`[X0 + 4]`). -/
  rc : BitVec 32
  hi : BitVec 32
  /-- The page-map reads: the L1 array (`[mapSlot]`), the L2 array and the page struct. -/
  l1 : BitVec 64
  l2 : BitVec 64
  pg : BitVec 64
  /-- The page's owner word (`[pg]`), `TPIDR_EL0`, local free head (`[pg + 24]`), `used`
  (`[pg + 16]`). -/
  own : BitVec 64
  tls : BitVec 64
  head : BitVec 64
  used : BitVec 32
  /-- The entry EL0 byte view. -/
  V : BitVec 64 → Option (BitVec 8)

namespace Ent
variable (e : Ent)

/-- The object. -/
abbrev a : BitVec 64 := e.g0[0]

/-- The GPR write of trace step `k`. -/
def stepG (k : Nat) (g : Vector (BitVec 64) 31) : Vector (BitVec 64) 31 :=
  match k with
  | 4 => g.setIfInBounds 29 (e.sp - 64#64)
  | 5 => g.setIfInBounds 8 (e.rc.setWidth 64)
  | 8 => g.setIfInBounds 19 0#64
  | 9 => g.setIfInBounds 21 0xa0000000#64
  | 10 => g.setIfInBounds 8 (e.hi.setWidth 64)
  | 11 => g.setIfInBounds 9 ((e.hi >>> 26).setWidth 64)
  | 14 => g.setIfInBounds 8 (e.hi.setWidth 64 >>> 13)
  | 15 => g.setIfInBounds 22 ((e.hi.setWidth 64 >>> 13) &&& 0x7f8#64)
  | 17 => g.setIfInBounds 30 (e.b + retMf)
  | 18 => g.setIfInBounds 8 (e.b + 0x473000#64)
  | 19 => g.setIfInBounds 9 (e.a >>> 26)
  | 20 => g.setIfInBounds 10 ((e.a >>> 16) &&& 0x1fff#64)
  | 21 => g.setIfInBounds 8 e.l1
  | 22 => g.setIfInBounds 1 e.a
  | 23 => g.setIfInBounds 9 ((e.a >>> 26) &&& 0x3ffffffff8#64)
  | 24 => g.setIfInBounds 8 e.l2
  | 25 => g.setIfInBounds 0 e.pg
  | 27 => g.setIfInBounds 8 e.own
  | 28 => g.setIfInBounds 9 e.tls
  | 31 => g.setIfInBounds 8 e.head
  | 32 => g.setIfInBounds 9 (e.used.setWidth 64)
  | 35 => g.setIfInBounds 8 ((e.used - 1#32).setWidth 64)
  | 39 => g.setIfInBounds 0 0#64
  | 41 => (g.setIfInBounds 20 e.g0[20]).setIfInBounds 19 e.g0[19]
  | 42 => (g.setIfInBounds 22 e.g0[22]).setIfInBounds 21 e.g0[21]
  | 43 => (g.setIfInBounds 24 e.g0[24]).setIfInBounds 23 e.g0[23]
  | 44 => (g.setIfInBounds 29 e.g0[29]).setIfInBounds 30 e.g0[30]
  | _ => g

/-- The GPRs at the start of trace step `k`. -/
def gAt : Nat → Vector (BitVec 64) 31
  | 0 => e.g0
  | k + 1 => e.stepG k (gAt k)

/-- `SP_EL0` at the start of trace step `k` (the frame is `[sp - 64, sp)` from step 1 to 44). -/
def spAt (k : Nat) : BitVec 64 := if 1 ≤ k ∧ k ≤ 44 then e.sp - 64#64 else e.sp

/-- The PC at the start of trace step `k` (the return address after the last `ret`). -/
def pcAt (k : Nat) : BitVec 64 :=
  if k < fastLen then e.b + entry + BitVec.ofNat 64 (4 * idx k) else e.g0[30]

/-- The memory write of trace step `k`: the four `stp` of the prologue, then `mi_free`'s local
free push (`[pg + 24] := a`, `[a] := head`) and `used - 1` (`[pg + 16]`). -/
def stepV (k : Nat) (W : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) :=
  match k with
  | 0 => Push.Ent.wr W (e.sp - 64#64) 16 (Push.Ent.le (e.g0[30] ++ e.g0[29]))
  | 1 => Push.Ent.wr W (e.sp - 48#64) 16 (Push.Ent.le (e.g0[23] ++ e.g0[24]))
  | 2 => Push.Ent.wr W (e.sp - 32#64) 16 (Push.Ent.le (e.g0[21] ++ e.g0[22]))
  | 3 => Push.Ent.wr W (e.sp - 16#64) 16 (Push.Ent.le (e.g0[19] ++ e.g0[20]))
  | 33 => Push.Ent.wr W (e.pg + 24#64) 8 (Push.Ent.le e.a)
  | 34 => Push.Ent.wr W e.a 8 (Push.Ent.le e.head)
  | 36 => Push.Ent.wr W (e.pg + 16#64) 4 (Push.Ent.le (e.used - 1#32))
  | _ => W

/-- The EL0 byte view at the start of trace step `k`. -/
def viewAt : Nat → BitVec 64 → Option (BitVec 8)
  | 0 => e.V
  | k + 1 => e.stepV k (viewAt k)

end Ent
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
