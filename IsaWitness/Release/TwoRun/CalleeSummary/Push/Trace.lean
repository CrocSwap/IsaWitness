/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Inv
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.SvebUserFrameV1
public import IsaWitness.Release.Export.ReadReadyView
/-!
# `Release.TwoRun.CalleeSummary.Push.Trace`: the push fast path's trace invariant (D2309 C1)

`Ent.Ok e`: the entry data's side conditions. These are the fast guard (`rc = 1`, `n + 1 ≤ c`),
the alignment and range of the frame `[sp - 32, sp)` and the object `[a, a + 24 + c)` in the low
VA half, their separation from each other and from the code, and the entry view's object fields.

`Inv e s0 k s`: `trace_user_run`'s `M` at trace step `k` (cycle start `s`, call entry `s0`):
- the GPRs, `SP_EL0` and the low EL0 byte view follow the trajectory (`gAt`, `spAt`, `viewAt`);
- the low vector halves, `ExtraKept` and `sysLocs` are kept from the entry;
- the code image is in place;
- `ReadDescDisjoint` holds;
- every store target is no-alias and EL0-writable;
- every load source is a Normal leaf;
- the configuration is the entry's;
- at the two conditional branches the taken condition holds.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

/-- The code image: byte `i` of `lean_byte_array_push` (little-endian words). -/
def img (i : Nat) : BitVec 8 := (word (i / 4)).extractLsb' (8 * (i % 4)) 8

/-- The code length in bytes (31 words). -/
abbrev codeLen : Nat := 124

/-- The highest link address the fast path touches (the end of its code; D2440 `LowImage`). -/
abbrev hiPush : Nat := 0x2c8614 + codeLen

namespace Ent
variable (e : Ent)

/-- The fast path's store targets (step 0, 1, 14, 15), as (VA, bytes). -/
def stores : List (BitVec 64 × Nat) :=
  [(e.sp - 32#64, 16), (e.sp - 16#64, 8), (e.a + e.n + 24#64, 1), (e.a + 8#64, 8)]

/-- The fast path's load sources (step 3, 8, 11, 16, 17), as (VA, bytes). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 8#64, 16), (e.a, 4), (e.a + 8#64, 8), (e.sp - 16#64, 8), (e.sp - 32#64, 16)]

/-- The entry data's side conditions. -/
structure Ok : Prop where
  /-- Exclusive: `m_rc = 1`. -/
  rc1 : e.rc = 1#32
  /-- Spare capacity: `n + 1 ≤ c`. -/
  room : e.n.toNat + 1 ≤ e.c.toNat
  /-- The frame `[sp - 32, sp)`: 16-aligned, low. -/
  spAl : e.sp.toNat % 16 = 0
  spLo : 32 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The object `[a, a + 24 + c)`: 8-aligned, low. -/
  aAl : e.a.toNat % 8 = 0
  aLo : e.a.toNat + 24 + e.c.toNat ≤ 2 ^ 55
  /-- The frame and the object are disjoint. -/
  disjSO : e.sp.toNat ≤ e.a.toNat ∨ e.a.toNat + 24 + e.c.toNat ≤ e.sp.toNat - 32
  /-- The code is disjoint from both. -/
  disjCS : e.pc0.toNat + codeLen ≤ e.sp.toNat - 32 ∨ e.sp.toNat ≤ e.pc0.toNat
  disjCO : e.pc0.toNat + codeLen ≤ e.a.toNat ∨ e.a.toNat + 24 + e.c.toNat ≤ e.pc0.toNat
  /-- The entry view holds the object's `m_rc`, size and capacity. -/
  vRc : ∀ j < 4, e.V (e.a + BitVec.ofNat 64 j) = some (le e.rc j)
  vN : ∀ j < 8, e.V (e.a + 8#64 + BitVec.ofNat 64 j) = some (le e.n j)
  vC : ∀ j < 8, e.V (e.a + 16#64 + BitVec.ofNat 64 j) = some (le e.c j)
  /-- The load base (D2440): 4 KiB-aligned, and the image stays in the low half. -/
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiPush

/-- The entry PC's address at the load base: `b + 0x2c8614`, no wrap (D2440). -/
theorem pc0_toNat (h : e.Ok) : e.pc0.toNat = e.b.toNat + 0x2c8614 :=
  KitPie.atB_toNat h.hl (by decide)

/-- The image at the load base stays in the low half. -/
theorem pc0_bound (h : e.Ok) : e.b.toNat + 0x2c8614 + codeLen ≤ 2 ^ 55 := by
  have := h.hl; unfold KitPie.LowImage hiPush at this; omega

/-- Code byte `i`'s address at the load base, no wrap. -/
theorem pc0_add_toNat (h : e.Ok) {i : Nat} (hi : i ≤ codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).toNat = e.b.toNat + 0x2c8614 + i := by
  have he : entry.toNat = 0x2c8614 := rfl
  have := KitPie.atB_ofNat_toNat (e := entry) (i := i) h.hl (by rw [he]; unfold hiPush; omega)
  rw [he] at this
  exact this

/-- Word-aligned code addresses stay word-aligned at a 4 KiB-aligned base. -/
theorem pc0_al (h : e.Ok) {j : Nat} (hj : j ≤ codeLen) (h4 : j % 4 = 0) :
    (e.pc0 + BitVec.ofNat 64 j).toNat % 4 = 0 := by
  rw [e.pc0_add_toNat h hj]
  have := h.hb; unfold KitPie.Aligned at this
  omega

/-- Every store range lies below `2 ^ 56` (D2473: modulo-tag footprints are exact there). -/
theorem stores_bound (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.spLo
  have := h.aLo
  have := h.room
  intro r hr
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> bv_omega

/-- On an untagged address, a store's modulo-tag footprint is its exact one. -/
theorem inFootX_of_inFoot (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores) {q : BitVec 64}
    (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) : KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

/-- The PC of a fast-path step at the load base. -/
theorem pcAt_lt {k : Nat} (hk : k < fastLen) :
    e.pcAt k = e.pc0 + BitVec.ofNat 64 (4 * idx k) := by
  unfold Ent.pcAt
  exact ite_eq_left_of_eq_true _ _ (eq_true hk)

/-- A closed link-address PC step carries to the load base (D2440: PC-relative arithmetic is
base-free). -/
theorem pcAt_shift {k j : Nat} (hk : k < fastLen) (hj : j < fastLen) {d : BitVec 64}
    (h : entry + BitVec.ofNat 64 (4 * idx k) + d = entry + BitVec.ofNat 64 (4 * idx j)) :
    e.pcAt k + d = e.pcAt j := by
  rw [e.pcAt_lt hk, e.pcAt_lt hj]
  have := congrArg (e.b + ·) h
  simp only [pc0, KitPie.atB, BitVec.add_assoc] at this ⊢
  exact this

end Ent

/-- **The push trace invariant** at step `k` from the call entry `s0`. -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  vlow : ∀ i : Fin 32, (s.regs._Z[i]).extractLsb' 0 128 = (s0.regs._Z[i]).extractLsb' 0 128
  extra : SvebM1b.ExtraKept s0.regs s.regs
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473: at a tagged twin of a written byte
  the store frame says nothing). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  ls : k = 7 → IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 s.regs.PSTATE = true
  eq : k = 10 → IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  /-- The memory frame since the entry (D2473): every low byte that is no tagged twin of a
  store byte reads as at the entry. -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.TwoRun.CalleeSummary.Push
