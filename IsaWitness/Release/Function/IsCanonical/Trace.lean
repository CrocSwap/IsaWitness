/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Inv
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-!
# `Release.Function.IsCanonical.Trace`: the early exit's entry conditions and invariant (D2496 Ph1)

Segment E writes no memory: its store list is empty, its byte view is the entry view at every
step, and its loads are the four limb pairs `[X0 + 8, X0 + 72)`.

`Ent.Ok`: the limb slots read as `l0`, …, `l7` in the entry view, the object is low, the
early-exit guard (some limb slot has a high-32 bit set)
and the load base (D2440).

`Inv e s0 k s`: `trace_framed_run`'s `M` at trace step `k`: the GPRs and `SP_EL0` follow
the trajectory, the system locations are the entry's, the low EL0 byte view is the entry view, the
code image is in place, `ReadDescDisjoint`, the load sources are Normal leaves, the
configuration is the entry's, at the `b.eq` (step 12) its condition fails, and the memory frame.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open Push.Ent (le)

/-- The image's link-address end (D2440 `LowImage` bound). -/
abbrev hiIsc : Nat := 0x1de470 + codeLen

namespace Ent
variable (e : Ent)

/-- Segment E's store targets: none. -/
def stores (_ : Ent) : List (BitVec 64 × Nat) := []

/-- Segment E's load sources (steps 0, 1, 2, 6), as (VA, bytes). -/
def loads : List (BitVec 64 × Nat) :=
  [(e.a + 8#64, 16), (e.a + 24#64, 16), (e.a + 40#64, 16), (e.a + 56#64, 16)]

/-- The byte view at the start of trace step `k`: the entry view (no stores). -/
def viewAt (_ : Nat) : BitVec 64 → Option (BitVec 8) := e.V

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.V (a + BitVec.ofNat 64 j) = some (le val j)

/-- The early exit's entry conditions. -/
structure Ok : Prop where
  /-- The limb slots `[X0 + 8, X0 + 72)` in the low VA half. -/
  aLo : e.a.toNat + 72 ≤ 2 ^ 55
  r0 : e.Reads (e.a + 8#64) e.l0
  r1 : e.Reads (e.a + 16#64) e.l1
  r2 : e.Reads (e.a + 24#64) e.l2
  r3 : e.Reads (e.a + 32#64) e.l3
  r4 : e.Reads (e.a + 40#64) e.l4
  r5 : e.Reads (e.a + 48#64) e.l5
  r6 : e.Reads (e.a + 56#64) e.l6
  r7 : e.Reads (e.a + 64#64) e.l7
  /-- The early-exit guard: some limb slot has a high-32 bit set. -/
  hi : e.oAll &&& 0xffffffff00000000#64 ≠ 0#64
  /-- The load base (D2440): 4 KiB-aligned, and the image stays in the low half. -/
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

/-- Word-aligned code addresses stay word-aligned at a 4 KiB-aligned base. -/
theorem pc0_al (h : e.Ok) {j : Nat} (hj : j ≤ codeLen) (h4 : j % 4 = 0) :
    (e.pc0 + BitVec.ofNat 64 j).toNat % 4 = 0 := by
  rw [e.pc0_add_toNat h hj]
  have := h.hb; unfold KitPie.Aligned at this
  omega

/-- The PC of an early-exit step at the load base. -/
theorem pcAt_lt {k : Nat} (hk : k < exitLen) :
    e.pcAt k = e.pc0 + BitVec.ofNat 64 (4 * k) := by
  unfold Ent.pcAt
  exact ite_eq_left_of_eq_true _ _ (eq_true hk)

theorem pcAt0 : e.pcAt 0 = e.pc0 := by
  rw [e.pcAt_lt (by decide)]; exact BitVec.add_zero _

/-- A fall-through step advances the early-exit PC by one word at any load base. -/
theorem pcAt_succ {k : Nat} (hk : k + 1 < exitLen) : e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  rw [e.pcAt_lt (by omega), e.pcAt_lt hk, BitVec.add_assoc]
  congr 1
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 1

end Ent

/-- The early exit's per-cycle invariant. -/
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
  /-- At the `b.eq` (step 12) the condition fails: the guard's `tst` left `Z = 0`. -/
  ne : k = 12 →
    IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 s.regs.PSTATE = false
  /-- The memory frame since the entry (D2473). -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.Function.IsCanonical
