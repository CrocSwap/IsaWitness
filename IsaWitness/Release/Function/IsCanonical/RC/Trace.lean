/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RC.Trajectory
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Inv
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.Function.IsCanonical.RC
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open Push.Ent (le)

/-- The image's link-address end (D2440 `LowImage` bound). -/
abbrev hiIsc : Nat := 0x1de470 + codeLen

namespace Ent
variable (e : Ent)

def stores (_ : Ent) : List (BitVec 64 × Nat) := []
def loads : List (BitVec 64 × Nat) := [(e.blk, 4)]

/-- The byte view at the start of trace step `k`: the entry view (no stores). -/
def viewAt (_ : Nat) : BitVec 64 → Option (BitVec 8) := e.V

/-- The `n / 8` bytes of `val` at `a` in the entry view. -/
def Reads {n : Nat} (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.V (a + BitVec.ofNat 64 j) = some (le val j)

structure Ok : Prop where
  blkLo : e.blk.toNat + 4 ≤ 2 ^ 55
  rc : e.Reads e.blk 1#32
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

end Ent

/-- The RC segment's per-cycle invariant. -/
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
  /-- At the `b.ne` (step 3) the condition fails: the decrement left `Z = 1`. -/
  ne : k = 3 →
    IsaWitness.Forms.Impl.Forms.Conditional.holds 1#4 s.regs.PSTATE = false
  /-- The memory frame since the entry (D2473). -/
  fr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
    el0ReadByte? (seeReset s) q = el0ReadByte? (seeReset s0) q

end IsaWitness.Release.Function.IsCanonical.RC
