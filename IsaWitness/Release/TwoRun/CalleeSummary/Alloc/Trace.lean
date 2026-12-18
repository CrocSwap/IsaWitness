/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.View
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-! Warm entry data conditions and per-cycle invariant. All load checks below use the
entry byte view after the preceding explicit writes. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

open Push.Ent (le)
/-- The image's link-address end (D2440 `LowImage` bound). -/
abbrev hiAlloc : Nat := 0x310cc8 + codeLen

namespace Ent

def Reads {n : Nat} (e : Ent) (k : Nat) (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (a + BitVec.ofNat 64 j) = some (le val j)

structure Ok (e : Ent) : Prop where
  warm : e.base ≠ 0#64
  spAl : e.sp.toNat % 16 = 0
  spLo : 32 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  tlsAl : (e.tls + 32#64).toNat % 16 = 0
  tlsLo : (e.tls + 32#64).toNat + 16 ≤ 2 ^ 55
  slotAl : e.slot.toNat % 8 = 0
  slotLo : e.slot.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 20 ≤ 2 ^ 55
  baseAl : e.base.toNat % 8 = 0
  baseLo : e.base.toNat + 8 ≤ 2 ^ 55
  code : ∀ i < codeLen, ¬ e.foot (e.pc0 + BitVec.ofNat 64 i)
  pairLo : e.Reads 10 (e.tls + 32#64) e.counter
  pairHi : e.Reads 10 (e.tls + 32#64 + 8#64) e.heap
  page : e.Reads 13 e.slot e.pg
  head : e.Reads 15 (e.pg + 8#64) e.base
  link : e.Reads 17 e.base e.next
  count : e.Reads 18 (e.pg + 16#64) e.used
  saved : e.Reads 24 (e.sp - 16#64) e.g0[19]
  fp : e.Reads 25 (e.sp - 32#64) e.g0[29]
  lr : e.Reads 25 (e.sp - 32#64 + 8#64) e.g0[30]
  /-- The run address of word 0 is word-aligned (D2497: 4-byte, not 4 KiB, so an image whose
  link entry is not `entry` is the instance at a shifted base, `Alloc.V2`). -/
  hb : e.b.toNat % 4 = 0
  hl : IsaWitness.Release.Export.KitPie.LowImage e.b hiAlloc

theorem pc0_toNat (e : Ent) (h : e.Ok) : e.pc0.toNat = e.b.toNat + 0x310cc8 :=
  KitPie.atB_toNat h.hl (by decide)

theorem pc0_bound (e : Ent) (h : e.Ok) : e.b.toNat + 0x310cc8 + codeLen ≤ 2 ^ 55 := by
  have := h.hl; unfold KitPie.LowImage hiAlloc at this; omega

theorem pc0_add_toNat (e : Ent) (h : e.Ok) {i : Nat} (hi : i ≤ codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).toNat = e.b.toNat + 0x310cc8 + i := by
  have he : entry.toNat = 0x310cc8 := rfl
  have := KitPie.atB_ofNat_toNat (e := entry) (i := i) h.hl
    (by rw [he]; unfold hiAlloc; omega)
  rw [he] at this
  exact this

/-- Word-aligned code addresses stay word-aligned at a 4 KiB-aligned base. -/
theorem pc0_al (e : Ent) (h : e.Ok) {j : Nat} (hj : j ≤ codeLen) (h4 : j % 4 = 0) :
    (e.pc0 + BitVec.ofNat 64 j).toNat % 4 = 0 := by
  rw [e.pc0_add_toNat h hj]
  have := h.hb
  omega

/-- The PC of a warm-path step at the load base. -/
theorem pcAt_lt (e : Ent) {k : Nat} (hk : k < warmLen) :
    e.pcAt k = e.pc0 + BitVec.ofNat 64 (4 * k) := by
  unfold Ent.pcAt
  exact ite_eq_left_of_eq_true _ _ (eq_true hk)

theorem pcAt0 (e : Ent) : e.pcAt 0 = e.pc0 := by
  rw [e.pcAt_lt (by decide)]; exact BitVec.add_zero _

/-- A fall-through step advances the warm-path PC by one word at any load base. -/
theorem pcAt_succ (e : Ent) {k : Nat} (hk : k + 1 < warmLen) :
    e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  rw [e.pcAt_lt (by omega), e.pcAt_lt hk, BitVec.add_assoc]
  congr 1
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 1

/-- Every store range lies below `2 ^ 56` (D2473: modulo-tag footprints are exact there). -/
theorem stores_bound (e : Ent) (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.spLo
  have := h.tlsLo
  have := h.pgLo
  have := h.baseLo
  intro r hr
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> bv_omega

/-- On an untagged address, a store's modulo-tag footprint is its exact one. -/
theorem inFootX_of_inFoot (e : Ent) (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64}
    (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) : KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

end Ent

structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls
  /-- The memory frame since the entry (D2473): every low byte that is no tagged twin of a
  store byte reads as at the entry. -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
