/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Frame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.WriteKeep
/-! The Local trace's memory side across a cycle (as `Alloc.TraceMem`, two code images). -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable {e : Ent}

theorem stepV_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepV k W x = W x := by
  unfold stepV
  split
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 64#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 48#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 32#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.sp - 16#64, 16), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.pg + 24#64, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.a, 8), by simp [stores], hx⟩)
  · exact Push.Ent.wr_out (by decide) (fun hx =>
      h ⟨(e.pg + 16#64, 4), by simp [stores], hx⟩)
  · rfl

theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (stepV_out k _ h).trans ih

theorem viewAt_codeDec (h : e.Ok) (k i : Nat) (hi : i < decLen) :
    e.viewAt k (e.b + entry + BitVec.ofNat 64 i) = e.V (e.b + entry + BitVec.ofNat 64 i) :=
  viewAt_out k (h.codeDec i hi)

theorem viewAt_codeMf (h : e.Ok) (k i : Nat) (hi : i < mfLen) :
    e.viewAt k (e.b + mfEntry + BitVec.ofNat 64 i) =
      e.V (e.b + mfEntry + BitVec.ofNat 64 i) :=
  viewAt_out k (h.codeMf i hi)

end Ent

/-- The code addresses are low. -/
theorem codeDec_untagged {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < decLen) :
    KitMem.Untagged (e.b + entry + BitVec.ofNat 64 i) := by
  apply KitMem.Untagged.of_lt
  have h0 : entry.toNat = 0x2bfea4 := rfl
  have hcl : decLen = 320 := rfl
  have hb := hok.bLo
  have h1 : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem codeDec_low {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < decLen) :
    (e.b + entry + BitVec.ofNat 64 i).getLsbD 55 = false :=
  (codeDec_untagged hok i hi).low

theorem codeMf_untagged {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < mfLen) :
    KitMem.Untagged (e.b + mfEntry + BitVec.ofNat 64 i) := by
  apply KitMem.Untagged.of_lt
  have h0 : mfEntry.toNat = 0x2f17c8 := rfl
  have hcl : mfLen = 120 := rfl
  have hb := hok.bLo
  have h1 : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem codeMf_low {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < mfLen) :
    (e.b + mfEntry + BitVec.ofNat 64 i).getLsbD 55 = false :=
  (codeMf_untagged hok i hi).low

section Mem
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- **The memory side of the trace invariant carries across a cycle's two hops**, given the
next view on the trajectory. -/
theorem Inv.memNext {e : Ent} {s0 s t sX : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    (h1 : Step.Hop (seeReset s) sX) (h2 : Step.Hop sX (seeReset t))
    (hv : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q) :
    Step.CodeImg (seeReset t) (e.b + entry) decLen imgDec ∧
      Step.CodeImg (seeReset t) (e.b + mfEntry) mfLen imgMf ∧
      IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset t) ∧
      (∀ r ∈ e.stores, WriteNoAlias (seeReset t) r.1 r.2) ∧
      (∀ r ∈ e.stores, ∀ i < r.2,
        (el0Write? (seeReset t) (r.1 + BitVec.ofNat 64 i)).isSome) ∧
      (∀ r ∈ e.loads, ∀ i < r.2, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t)
        (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s0) q := by
  refine ⟨Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.codeDec,
    Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.codeMf, h2.rdd (h1.rdd hI.rdd),
    fun r hr => h2.wna (h1.wna (hI.wna r hr)),
    fun r hr i hi => Step.Hop.writable h2 (Step.Hop.writable h1 (hI.wr r hr i hi)),
    fun r hr i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (hI.nl r hr i hi)),
    fun q => (h2.2 q).trans ((h1.2 q).trans (hI.cfg q))⟩
  · rw [hv _ (codeDec_untagged hok i hi), hI.view _ (codeDec_untagged hok i hi),
      Ent.viewAt_codeDec hok,
      Ent.viewAt_codeDec hok] <;> exact hi
  · rw [hv _ (codeMf_untagged hok i hi), hI.view _ (codeMf_untagged hok i hi),
      Ent.viewAt_codeMf hok,
      Ent.viewAt_codeMf hok] <;> exact hi

end Mem
end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
