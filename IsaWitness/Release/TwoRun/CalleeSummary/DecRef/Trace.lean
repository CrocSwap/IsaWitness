/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Inv
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Trace
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Trace`: the Local path's trace invariant (D2309 C3)

`Ent.Ok e`: the entry data's side conditions. These are the Local guards (`m_rc = 1`, the tag and
field-count tests, a mapped page whose owner is `TPIDR_EL0`, `used ≥ 2`), the alignment and range
of the frame `[sp - 64, sp)`, the header `[a, a + 8)`, the page metadata `[pg, pg + 24)` and the
two map slots in the low VA half, the separation of the three written ranges from each other and
from both code images, and the entry view's loaded words.

`Inv e s0 k s`: as `Push.Inv`, over two code images. `lean_dec_ref_cold` (80 words at `entry`)
and `mi_free` (30 words at `mfEntry`) are about 200 KB apart, so one image would claim the gap.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

/-- `mi_free`'s entry PC (word `kMf`). -/
abbrev mfEntry : BitVec 64 := 0x2f17c8#64

/-- The page map's L1 slot (`adrp x8, 0x473000; ldr x8, [x8, #3584]`). -/
abbrev mapSlot : BitVec 64 := 0x473e00#64

/-- `lean_dec_ref_cold`'s code image: byte `i` (80 words, little-endian). -/
def imgDec (i : Nat) : BitVec 8 := (word (i / 4)).extractLsb' (8 * (i % 4)) 8

/-- `mi_free`'s code image: byte `i` (30 words from `kMf`). -/
def imgMf (i : Nat) : BitVec 8 := (word (kMf + i / 4)).extractLsb' (8 * (i % 4)) 8

abbrev decLen : Nat := 320
abbrev mfLen : Nat := 120

namespace Ent
variable (e : Ent)

/-- The L2 slot (`[l1 + ((a >>> 26) &&& 0x3ffffffff8)]`) and the page slot
(`[l2 + ((a >>> 16) &&& 0x1fff) * 8]`). -/
abbrev l1Slot : BitVec 64 := e.l1 + ((e.a >>> 26) &&& 0x3ffffffff8#64)
abbrev l2Slot : BitVec 64 := e.l2 + (((e.a >>> 16) &&& 0x1fff#64) <<< 3)

/-- The Local path's store targets (steps 0-3, 33, 34, 36), as (VA, bytes). -/
def stores : List (BitVec 64 × Nat) :=
  [(e.sp - 64#64, 16), (e.sp - 48#64, 16), (e.sp - 32#64, 16), (e.sp - 16#64, 16),
    (e.pg + 24#64, 8), (e.a, 8), (e.pg + 16#64, 4)]

/-- The Local path's load sources (steps 5, 10, 21, 24, 25, 27, 31, 32, 41-44). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a, 4), (e.a + 4#64, 4), (mapSlot, 8), (e.l1Slot, 8), (e.l2Slot, 8), (e.pg, 8),
    (e.pg + 24#64, 8), (e.pg + 16#64, 4),
    (e.sp - 16#64, 16), (e.sp - 32#64, 16), (e.sp - 48#64, 16), (e.sp - 64#64, 16)]

/-- `[x, x + n)` and `[y, y + m)` are disjoint (as naturals, no wrap). -/
abbrev Apart (x : BitVec 64) (n : Nat) (y : BitVec 64) (m : Nat) : Prop :=
  x.toNat + n ≤ y.toNat ∨ y.toNat + m ≤ x.toNat

/-- The entry data's side conditions. -/
structure Ok : Prop where
  /-- The guards: `m_rc = 1`; tag `≤ 0x3c` after `>>> 26`; no field count; a mapped page owned
  by this thread; `used - 1 ≠ 0`. -/
  rc1 : e.rc = 1#32
  tag : (e.hi >>> 26).toNat ≤ 0x3c
  noObjs : ((e.hi.setWidth 64 >>> 13) &&& 0x7f8#64).setWidth 32 = 0#32
  pgNz : e.pg ≠ 0#64
  owner : e.own = e.tls
  used2 : 2 ≤ e.used.toNat
  /-- The frame `[sp - 64, sp)`: 16-aligned, low. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 64 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The header `[a, a + 8)` and page metadata `[pg, pg + 24)`: 8-aligned, low. -/
  aAl : e.a.toNat % 8 = 0
  aLo : e.a.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 24 ≤ 2 ^ 55
  /-- The map slots: 8-aligned, low. -/
  l1Al : e.l1.toNat % 8 = 0
  l1Lo : e.l1Slot.toNat + 8 ≤ 2 ^ 55
  l2Al : e.l2.toNat % 8 = 0
  l2Lo : e.l2Slot.toNat + 8 ≤ 2 ^ 55
  /-- The three written ranges are pairwise apart, and apart from both code images. -/
  disjFA : Apart (e.sp - 64#64) 64 e.a 8
  disjFP : Apart (e.sp - 64#64) 64 e.pg 24
  disjAP : Apart e.a 8 e.pg 24
  disjCF : Apart entry decLen (e.sp - 64#64) 64 ∧ Apart mfEntry mfLen (e.sp - 64#64) 64
  disjCA : Apart entry decLen e.a 8 ∧ Apart mfEntry mfLen e.a 8
  disjCP : Apart entry decLen e.pg 24 ∧ Apart mfEntry mfLen e.pg 24
  /-- The entry view holds the loaded words. -/
  vRc : ∀ j < 4, e.V (e.a + BitVec.ofNat 64 j) = some (Push.Ent.le e.rc j)
  vHi : ∀ j < 4, e.V (e.a + 4#64 + BitVec.ofNat 64 j) = some (Push.Ent.le e.hi j)
  vMap : ∀ j < 8, e.V (mapSlot + BitVec.ofNat 64 j) = some (Push.Ent.le e.l1 j)
  vL1 : ∀ j < 8, e.V (e.l1Slot + BitVec.ofNat 64 j) = some (Push.Ent.le e.l2 j)
  vL2 : ∀ j < 8, e.V (e.l2Slot + BitVec.ofNat 64 j) = some (Push.Ent.le e.pg j)
  vOwn : ∀ j < 8, e.V (e.pg + BitVec.ofNat 64 j) = some (Push.Ent.le e.own j)
  vHead : ∀ j < 8, e.V (e.pg + 24#64 + BitVec.ofNat 64 j) = some (Push.Ent.le e.head j)
  vUsed : ∀ j < 4, e.V (e.pg + 16#64 + BitVec.ofNat 64 j) = some (Push.Ent.le e.used j)

end Ent

/-- **The Local trace invariant** at step `k` from the call entry `s0`. -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  vlow : ∀ i : Fin 32, (s.regs._Z[i]).extractLsb' 0 128 = (s0.regs._Z[i]).extractLsb' 0 128
  extra : SvebM1b.ExtraKept s0.regs s.regs
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  view : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? (seeReset s) q = e.viewAt k q
  codeDec : Step.CodeImg (seeReset s) entry decLen imgDec
  codeMf : Step.CodeImg (seeReset s) mfEntry mfLen imgMf
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  /-- The four conditional branches: `b.eq` taken (7); `b.hi`, `b.ne`, `b.eq` not (13, 30, 37). -/
  eq7 : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  hi13 : k = 13 → IsaWitness.Forms.Impl.Forms.Conditional.holds 8#4 s.regs.PSTATE = false
  ne30 : k = 30 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  eq37 : k = 37 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false

theorem mfEntry_eq : mfEntry = entry + BitVec.ofNat 64 (4 * kMf) := by decide

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
