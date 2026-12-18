/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Frame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-!
# `Release.Function.IsCanonical.Main.Trace`: segment A's entry conditions and invariant

`Ent.Ok`: the limb slots read as `l0`, …, `l7` in the entry view, the guard passes (no limb slot
has a high-32 bit set), the stack and the image are low, and the frame misses the code. `Inv`:
the per-cycle invariant (as segment E's, the `b.eq` condition now holding at step 12).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.Function.IsCanonical.Main
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open Push.Ent (le)
set_option autoImplicit false

/-- The image's link-address end (D2440 `LowImage` bound). -/
abbrev hiIsc : Nat := 0x1de470 + codeLen

namespace Ent
variable (e : Ent)

/-- Segment A's load sources (steps 0, 1, 2, 6), as (VA, bytes). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 8#64, 16), (e.a + 24#64, 16), (e.a + 40#64, 16), (e.a + 56#64, 16)]

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.V (a + BitVec.ofNat 64 j) = some (le val j)

/-- Segment A's entry conditions. -/
structure Ok : Prop where
  aLo : e.a.toNat + 72 ≤ 2 ^ 55
  r0 : e.Reads (e.a + 8#64) e.l0
  r1 : e.Reads (e.a + 16#64) e.l1
  r2 : e.Reads (e.a + 24#64) e.l2
  r3 : e.Reads (e.a + 32#64) e.l3
  r4 : e.Reads (e.a + 40#64) e.l4
  r5 : e.Reads (e.a + 48#64) e.l5
  r6 : e.Reads (e.a + 56#64) e.l6
  r7 : e.Reads (e.a + 64#64) e.l7
  /-- The guard passes: no limb slot has a high-32 bit set. -/
  lo : e.oAll &&& 0xffffffff00000000#64 = 0#64
  spAl : e.sp.toNat % 16 = 0
  spLo : 64 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  /-- The frame misses the code. -/
  code : ∀ i < codeLen, ¬ e.foot (e.pc0 + BitVec.ofNat 64 i)
  hb : KitPie.Aligned e.b
  hl : KitPie.LowImage e.b hiIsc

theorem pc0_toNat (h : e.Ok) : e.pc0.toNat = e.b.toNat + 0x1de470 :=
  KitPie.atB_toNat h.hl (by decide)

theorem pc0_bound (h : e.Ok) : e.b.toNat + 0x1de470 + codeLen ≤ 2 ^ 55 := by
  have := h.hl; unfold KitPie.LowImage hiIsc at this; omega

theorem pc0_add_toNat (h : e.Ok) {i : Nat} (hi : i ≤ codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).toNat = e.b.toNat + 0x1de470 + i := by
  have he : entry.toNat = 0x1de470 := rfl
  have := KitPie.atB_ofNat_toNat (e := entry) (i := i) h.hl
    (by rw [he]; unfold hiIsc; omega)
  rw [he] at this
  exact this

theorem pc0_al (h : e.Ok) {j : Nat} (hj : j ≤ codeLen) (h4 : j % 4 = 0) :
    (e.pc0 + BitVec.ofNat 64 j).toNat % 4 = 0 := by
  rw [e.pc0_add_toNat h hj]
  have := h.hb; unfold KitPie.Aligned at this
  omega

theorem pcAt0 : e.pcAt 0 = e.pc0 := BitVec.add_zero _

/-- A fall-through step advances the PC by one word (all but the taken `b.eq`). -/
theorem pcAt_succ {k : Nat} (hk : k ≠ 12) : e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]
  congr 1
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 1
  unfold idx
  split <;> split <;> omega

/-- The frame lies below `2 ^ 56`. -/
theorem stores_bound (h : e.Ok) : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2 ^ 56 := by
  have := h.spLo
  intro r hr
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> bv_omega

theorem inFootX_of_inFoot (h : e.Ok) {r : BitVec 64 × Nat} (hr : r ∈ e.stores)
    {q : BitVec 64}
    (hq : KitMem.Untagged q) (hf : KitMem.InFoot r.1 r.2 q) : KitMem.InFootX r.1 r.2 q :=
  (KitMem.inFoot_iff_inFootX (Nat.lt_trans hq (by decide)) (e.stores_bound h r hr)).1 hf

theorem stepV_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepV k W x = W x := by
  unfold stepV
  split
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 64#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 48#64, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 32#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 16#64, 16), by simp [stores], hx⟩)
  · rfl

theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (e.stepV_out k _ h).trans ih

/-- Before the frame (steps up to 12) a step writes no byte. -/
theorem stepV_pre {k : Nat} (hk : k < 13) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV k W = W := by
  unfold stepV
  split <;> first | omega | rfl

/-- The view up to the frame is the entry view. -/
theorem viewAt_pre : ∀ k, k ≤ 13 → e.viewAt k = e.V
  | 0, _ => rfl
  | k + 1, hk => by
    show e.stepV k (e.viewAt k) = e.V
    rw [e.stepV_pre (by omega), viewAt_pre k (by omega)]

theorem viewAt_code (h : e.Ok) (k i : Nat) (hi : i < codeLen) :
    e.viewAt k (e.pc0 + BitVec.ofNat 64 i) = e.V (e.pc0 + BitVec.ofNat 64 i) :=
  e.viewAt_out k (h.code i hi)

end Ent

/-- Segment A's per-cycle invariant. -/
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
  /-- At the `b.eq` (step 12) the condition holds: the guard's `tst` left `Z = 1`. -/
  eq : k = 12 →
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = true
  /-- The memory frame since the entry (D2473). -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.Function.IsCanonical.Main
