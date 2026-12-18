/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Frame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-!
# `Release.Function.IsCanonical.SegB.Trace`: segment B's entry conditions and invariant

`Ent.Ok`: the half-word at `blk + 4`, the GOT slot and the global read as `h`, `got`, `nv` in the
entry view; the block, the global and the image (up to the GOT) are low; the block stores miss
the code, the GOT slot and the global. `Inv`: the per-cycle invariant (segment A's, without the
branch condition).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open Push.Ent (le)
set_option autoImplicit false

/-- The image's link-address end through the GOT slot (D2440 `LowImage` bound). -/
abbrev hiGot : Nat := 0x45ae98

namespace Ent
variable (e : Ent)

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.V (a + BitVec.ofNat 64 j) = some (le val j)

/-- Segment B's entry conditions. -/
structure Ok : Prop where
  blkLo : e.blk.toNat + 40 ≤ 2 ^ 55
  rh : e.Reads (e.blk + 4#64) e.h
  rg : e.Reads e.gotA e.got
  rn : e.Reads e.got e.nv
  gLo : e.got.toNat + 8 ≤ 2 ^ 55
  /-- The block stores miss the code, the GOT slot and the global. -/
  code : ∀ i < codeLen, ¬ e.foot (e.pc0 + BitVec.ofNat 64 i)
  gotOut : ∀ i < 8, ¬ e.foot (e.gotA + BitVec.ofNat 64 i)
  nOut : ∀ i < 8, ¬ e.foot (e.got + BitVec.ofNat 64 i)
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiGot

theorem pc0_toNat (h : e.Ok) : e.pc0.toNat = e.b.toNat + 0x1de470 :=
  KitPie.atB_toNat h.hl (by decide)

theorem pc0_bound (h : e.Ok) : e.b.toNat + 0x1de470 + codeLen ≤ 2 ^ 55 := by
  have := h.hl; unfold KitPie.LowImage hiGot at this; have : codeLen = 228 := rfl; omega

theorem pc0_add_toNat (h : e.Ok) {i : Nat} (hi : i ≤ codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).toNat = e.b.toNat + 0x1de470 + i := by
  have he : entry.toNat = 0x1de470 := rfl
  have := KitPie.atB_ofNat_toNat (e := entry) (i := i) h.hl
    (by rw [he]; unfold hiGot; have : codeLen = 228 := rfl; omega)
  rw [he] at this
  exact this

theorem pc0_al (h : e.Ok) {j : Nat} (hj : j ≤ codeLen) (h4 : j % 4 = 0) :
    (e.pc0 + BitVec.ofNat 64 j).toNat % 4 = 0 := by
  rw [e.pc0_add_toNat h hj]
  have := h.hb; unfold KitPie.Aligned at this
  omega

/-- Every step advances the PC by one word. -/
theorem pcAt_succ (k : Nat) : e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]
  congr 1
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 1

/-- The block lies below `2 ^ 56`. -/
theorem stores_bound (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.blkLo
  intro r hr
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> bv_omega

theorem inFootX_of_inFoot (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64}
    (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) : KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

theorem stepV_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepV k W x = W x := by
  unfold stepV
  split
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.blk + 8#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.blk, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.blk + 24#64, 16), by simp [stores], hx⟩)
  · rfl

theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (e.stepV_out k _ h).trans ih

theorem viewAt_code (h : e.Ok) (k i : Nat) (hi : i < codeLen) :
    e.viewAt k (e.pc0 + BitVec.ofNat 64 i) = e.V (e.pc0 + BitVec.ofNat 64 i) :=
  e.viewAt_out k (h.code i hi)

end Ent

/-- Segment B's per-cycle invariant. -/
structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.sp
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  /-- The trajectory view, on untagged addresses (D2473). -/
  view : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) e.pc0 codeLen img
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads ++ e.stores, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  /-- The memory frame since the entry (D2473). -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.Function.IsCanonical.SegB
