/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Frame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.WriteKeep
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable {e : Ent}

theorem stepV_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepV k W x = W x := by
  unfold stepV
  split
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 32#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 16#64, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.tls + 32#64, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.base, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.pg + 8#64, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.pg + 16#64, 4), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.base + 4#64, 2), by simp [stores], hx⟩)
  · rfl

theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (stepV_out k _ h).trans ih

theorem viewAt_code (h : e.Ok) (k i : Nat) (hi : i < codeLen) :
    e.viewAt k (e.pc0 + BitVec.ofNat 64 i) = e.V (e.pc0 + BitVec.ofNat 64 i) :=
  viewAt_out k (h.code i hi)

end Ent

/-- The code addresses are low. -/
theorem code_low (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

/-- The code addresses are untagged (D2473). -/
theorem code_untagged (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    KitMem.Untagged (e.pc0 + BitVec.ofNat 64 i) := by
  unfold KitMem.Untagged
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

section Mem
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- **The memory side of the trace invariant carries across a cycle's two hops**, given the
next view on the trajectory. -/
theorem Inv.memNext {e : Ent} {s0 s t sX : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    (h1 : Step.Hop (seeReset s) sX) (h2 : Step.Hop sX (seeReset t))
    (hv : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q) :
    Step.CodeImg (seeReset t) e.pc0 codeLen img ∧
      IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset t) ∧
      (∀ r ∈ e.stores, WriteNoAlias (seeReset t) r.1 r.2) ∧
      (∀ r ∈ e.stores, ∀ i < r.2,
        (el0Write? (seeReset t) (r.1 + BitVec.ofNat 64 i)).isSome) ∧
      (∀ r ∈ e.loads, ∀ i < r.2, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t)
        (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s0) q := by
  refine ⟨Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.code, h2.rdd (h1.rdd hI.rdd),
    fun r hr => h2.wna (h1.wna (hI.wna r hr)),
    fun r hr i hi => Step.Hop.writable h2 (Step.Hop.writable h1 (hI.wr r hr i hi)),
    fun r hr i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (hI.nl r hr i hi)),
    fun q => (h2.2 q).trans ((h1.2 q).trans (hI.cfg q))⟩
  rw [hv _ (code_untagged e hok i hi), hI.view _ (code_untagged e hok i hi), Ent.viewAt_code hok,
    Ent.viewAt_code hok] <;>
    exact hi

end Mem
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
