/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Inv
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
/-!
# `Release.TwoRun.CalleeSummary.FreeObj.Trace`: the v2 free path's trace invariant (D2507)

`Ent.Ok e`, ported from `DecRef.Ent.Ok`. It has:
- the guards: a constructor tag (`< 0xf5`), a mapped page owned by this thread, `used >= 2`;
- the alignment and low-half range of the header, the page metadata and the two map slots;
- neither code image written;
- each load's value in the view at its step (`Reads`).

`Inv e s0 k s` is `DecRef.Inv` over the two v2 images (`lean_free_object`, 29 words; `mi_free`,
21 words), with the five `b.cond` flags (`Conds`). There is no frame and `SP_EL0` is constant.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

abbrev foLen : Nat := 116
abbrev mfLen : Nat := 84

namespace Ent
variable (e : Ent)

/-- The L2 slot (`[l1 + ((a >>> 26) &&& 0x3ffffffff8)]`) and the page slot
(`[l2 + ((a >>> 16) &&& 0x1fff) * 8]`). -/
abbrev l1Slot : BitVec 64 := e.l1 + ((e.a >>> 26) &&& 0x3ffffffff8#64)
abbrev l2Slot : BitVec 64 := e.l2 + (((e.a >>> 16) &&& 0x1fff#64) <<< 3)

/-- The store targets (steps 24, 25, 27), as (VA, bytes). -/
def stores : List (BitVec 64 × Nat) :=
  [(e.pg + 24#64, 8), (e.a, 8), (e.pg + 16#64, 4)]

/-- The load sources (steps 0, 12, 15, 16, 18, 22, 23). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 4#64, 4), (e.b + mapSlot, 8), (e.l1Slot, 8), (e.l2Slot, 8), (e.pg, 8),
    (e.pg + 24#64, 8), (e.pg + 16#64, 4)]

/-- `x` is in a store target. -/
def foot (x : BitVec 64) : Prop := ∃ r ∈ e.stores, InFootX r.1 r.2 x

/-- The view at step `k` holds `val` little-endian at `a`. -/
def Reads {n : Nat} (k : Nat) (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (a + BitVec.ofNat 64 j) = some (Push.Ent.le val j)

/-- The entry data's side conditions. -/
structure Ok : Prop where
  /-- The guards: a constructor tag; a mapped page owned by this thread; `used - 1 ≠ 0`. -/
  tag : (e.hi >>> 24).toNat < 0xf5
  pgNz : e.pg ≠ 0#64
  owner : e.own = e.tls
  used2 : 2 ≤ e.used.toNat
  /-- The load base: 4K-aligned, and the image's used span `[b, b + 0x473dc8)` low. -/
  bAl : e.b.toNat % 4096 = 0
  bLo : e.b.toNat + 0x473dc8 ≤ 2 ^ 55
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
  codeFo : ∀ i < foLen, ¬ e.foot (e.b + foEntry + BitVec.ofNat 64 i)
  codeMf : ∀ i < mfLen, ¬ e.foot (e.b + mfEntry + BitVec.ofNat 64 i)
  /-- Each load reads its value at its step. -/
  hiR : e.Reads 0 (e.a + 4#64) e.hi
  mapR : e.Reads 12 (e.b + mapSlot) e.l1
  l1R : e.Reads 15 e.l1Slot e.l2
  l2R : e.Reads 16 e.l2Slot e.pg
  ownR : e.Reads 18 e.pg e.own
  headR : e.Reads 22 (e.pg + 24#64) e.head
  usedR : e.Reads 23 (e.pg + 16#64) e.used

end Ent

/-- The flag conditions at the five `b.cond`: `b.le` taken (3), `b.eq` not (5), `b.ne` taken (7);
in `mi_free`, `b.ne` not (21); `Z = 0` from `subs` (26) carried over the `str` (27) to the
`b.eq` (28). -/
structure Conds (k : Nat) (s : State) : Prop where
  le3 : k = 3 → IsaWitness.Forms.Impl.Forms.Conditional.holds 13#4 s.regs.PSTATE = true
  eq5 : k = 5 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  ne7 : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = true
  ne21 : k = 21 → IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  eq27 : k = 27 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  eq28 : k = 28 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false

/-- Off the flag steps the flag conditions are vacuous. -/
theorem Conds.off {k : Nat} {s : State} (h3 : k ≠ 3) (h5 : k ≠ 5) (h7 : k ≠ 7) (h21 : k ≠ 21)
    (h27 : k ≠ 27) (h28 : k ≠ 28) : Conds k s :=
  ⟨fun h => absurd h h3, fun h => absurd h h5, fun h => absurd h h7, fun h => absurd h h21,
    fun h => absurd h h27, fun h => absurd h h28⟩

/-- Every store range lies below `2 ^ 56` (D2473: modulo-tag footprints are exact there). -/
theorem Ent.stores_bound (e : Ent) (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.aLo
  have := h.pgLo
  intro r hr
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> bv_omega

/-- On an untagged address, a store's modulo-tag footprint is its exact one. -/
theorem Ent.inFootX_of_inFoot (e : Ent) (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64} (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) :
    KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

/-- **The free path's trace invariant** at step `k` from the call entry `s0` (as `DecRef.Inv`,
over the two v2 code images, with the branch flags). -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  codeFo : Step.CodeImg (seeReset s) (e.b + foEntry) foLen foImg
  codeMf : Step.CodeImg (seeReset s) (e.b + mfEntry) mfLen mfImg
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

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
