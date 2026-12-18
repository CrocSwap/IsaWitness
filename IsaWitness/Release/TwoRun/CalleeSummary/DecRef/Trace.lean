/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Inv
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Trace`: the Local path's trace invariant (D2309 C3)

`Ent.Ok e`, in `Alloc.Ok`'s style: the Local guards (`m_rc = 1`, the tag and field-count tests, a
mapped page whose owner is `TPIDR_EL0`, `used ≥ 2`); the alignment and range of the frame
`[sp - 64, sp)`, the header, the page metadata and the two map slots in the low VA half; neither
code image written; and each load's value in the view at its step (`Reads`).

Addresses are `b + link` for the load base `e.b` (Doug D2440; `b = 0` is the link form).

`Inv e s0 k s`: as `Alloc.Inv`, with the four `b.cond` flags (`Conds`) and two code images:
`lean_dec_ref_cold` (80 words at `entry`) and `mi_free` (30 words at `mfEntry`) are about 200 KB
apart, so one image would claim the gap.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

/-- `mi_free`'s entry (word `kMf`), as a link address. -/
abbrev mfEntry : BitVec 64 := 0x2f17c8#64

/-- The page map's L1 slot (`adrp x8, 0x473000; ldr x8, [x8, #3584]`), as a link address. -/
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
  [(e.a, 4), (e.a + 4#64, 4), (e.b + mapSlot, 8), (e.l1Slot, 8), (e.l2Slot, 8), (e.pg, 8),
    (e.pg + 24#64, 8), (e.pg + 16#64, 4),
    (e.sp - 16#64, 16), (e.sp - 32#64, 16), (e.sp - 48#64, 16), (e.sp - 64#64, 16)]

/-- `x` is in a store target. -/
def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

/-- The view at step `k` holds `val` little-endian at `a`. -/
def Reads {n : Nat} (k : Nat) (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (a + BitVec.ofNat 64 j) = some (Push.Ent.le val j)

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
  /-- The load base: 4K-aligned, and the image's used span `[b, b + 0x473e08)` low. -/
  bAl : e.b.toNat % 4096 = 0
  bLo : e.b.toNat + 0x473e08 ≤ 2 ^ 55
  /-- The frame `[sp - 64, sp)`: 16-aligned, low. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 64 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The header `[a, a + 8)` and page metadata `[pg, pg + 32)`: 8-aligned, low. -/
  aAl : e.a.toNat % 8 = 0
  aLo : e.a.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 32 ≤ 2 ^ 55
  /-- The map slots: 8-aligned, low. -/
  l1Al : e.l1Slot.toNat % 8 = 0
  l1Lo : e.l1Slot.toNat + 8 ≤ 2 ^ 55
  l2Al : e.l2Slot.toNat % 8 = 0
  l2Lo : e.l2Slot.toNat + 8 ≤ 2 ^ 55
  /-- Neither code image is written. -/
  codeDec : ∀ i < decLen, ¬ e.foot (e.b + entry + BitVec.ofNat 64 i)
  codeMf : ∀ i < mfLen, ¬ e.foot (e.b + mfEntry + BitVec.ofNat 64 i)
  /-- Each load reads its value at its step. -/
  rcR : e.Reads 5 e.a e.rc
  hiR : e.Reads 10 (e.a + 4#64) e.hi
  mapR : e.Reads 21 (e.b + mapSlot) e.l1
  l1R : e.Reads 24 e.l1Slot e.l2
  l2R : e.Reads 25 e.l2Slot e.pg
  ownR : e.Reads 27 e.pg e.own
  headR : e.Reads 31 (e.pg + 24#64) e.head
  usedR : e.Reads 32 (e.pg + 16#64) e.used
  /-- The frame reads back the callee-saved registers (steps 41-44). -/
  r20 : e.Reads 41 (e.sp - 16#64) e.g0[20]
  r19 : e.Reads 41 (e.sp - 8#64) e.g0[19]
  r22 : e.Reads 42 (e.sp - 32#64) e.g0[22]
  r21 : e.Reads 42 (e.sp - 24#64) e.g0[21]
  r24 : e.Reads 43 (e.sp - 48#64) e.g0[24]
  r23 : e.Reads 43 (e.sp - 40#64) e.g0[23]
  fp : e.Reads 44 (e.sp - 64#64) e.g0[29]
  lr : e.Reads 44 (e.sp - 56#64) e.g0[30]

end Ent

/-- The flag conditions at the four `b.cond`: `b.eq` taken (7); `b.hi`, `b.ne`, `b.eq` not
(13, 30, 37); and `Z = 0` from `subs` (35) carried over the `str` (36) to the `b.eq`. -/
structure Conds (k : Nat) (s : State) : Prop where
  eq7 : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  hi13 : k = 13 → IsaWitness.Forms.Impl.Forms.Conditional.holds 8#4 s.regs.PSTATE = false
  ne30 : k = 30 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  eq36 : k = 36 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  eq37 : k = 37 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false

/-- Off the flag steps the flag conditions are vacuous. -/
theorem Conds.off {k : Nat} {s : State} (h7 : k ≠ 7) (h13 : k ≠ 13) (h30 : k ≠ 30)
    (h36 : k ≠ 36) (h37 : k ≠ 37) : Conds k s :=
  ⟨fun h => absurd h h7, fun h => absurd h h13, fun h => absurd h h30, fun h => absurd h h36,
    fun h => absurd h h37⟩

/-- Every store range lies below `2 ^ 56` (D2473: modulo-tag footprints are exact there). -/
theorem Ent.stores_bound (e : Ent) (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.spLo
  have := h.aLo
  have := h.pgLo
  intro r hr
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> bv_omega

/-- On an untagged address, a store's modulo-tag footprint is its exact one. -/
theorem Ent.inFootX_of_inFoot (e : Ent) (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64} (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) :
    KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

/-- **The Local trace invariant** at step `k` from the call entry `s0` (as `Alloc.Inv`, over two
code images, with the branch flags). -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  codeDec : Step.CodeImg (seeReset s) (e.b + entry) decLen imgDec
  codeMf : Step.CodeImg (seeReset s) (e.b + mfEntry) mfLen imgMf
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls
  conds : Conds k s
  /-- The memory frame since the entry (D2473): every low byte that is no tagged twin of a
  store byte reads as at the entry. -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

theorem mfEntry_eq : mfEntry = entry + BitVec.ofNat 64 (4 * kMf) := by decide

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
