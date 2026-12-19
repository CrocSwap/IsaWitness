/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Proof.S3V2.TakenInv

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false


/-- All memory fields transfer through the execution invariant. The non-NV2
endian lemma leaves exactly the NV2 case of the all-access field. -/
theorem backed_at_call [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {s t : State} (h : DataMemoryBacked s) (inv : ExecInvW W s t) :
    DataMemoryBacked t ↔ runVal (BigEndian .AccessType_NV2) t = some false := by
  refine ⟨fun b => b.littleEndian _, fun nv => ?_⟩
  have eq := inv.1.1.2.2.2.2.1
  have ti := inv.1.1.2.2.2.2.2
  have keep : ∀ p, BackedRam s p → BackedRam t p :=
    fun p hp => ⟨ti.2.2.2 p hp.1, hp.2⟩
  constructor
  · intro x
    rw [eq]
    exact h.cfg x
  · intro x c hc a nf d hd i hi
    rw [eq] at hc
    rw [(takenInv_translate' ti hc a).1] at hd
    exact keep _ (h.walkBacked x c hc a nf d hd i hi)
  · intro x c hc a nf alt ha p attrs ng gp ok
    rw [eq] at hc
    obtain ⟨old, ho, out⟩ := (takenInv_translate' ti hc a).2 alt ha p attrs ng gp ok
    obtain ⟨bound, ram⟩ := h.pageBacked x c hc a nf old ho p attrs ng gp out
    exact ⟨bound, fun i hi => keep _ (ram i hi)⟩
  · intro x c hc a nf wr alt ha p attrs ng gp ok y k hk ac d hd
    rw [eq] at hc hk
    rw [(takenInv_translate' ti hk ac).1] at hd
    obtain ⟨old, ho, out⟩ := (takenInv_translate' ti hc a).2 alt ha p attrs ng gp ok
    exact h.tablesProtected x c hc a nf wr old ho p attrs ng gp out y k hk ac d hd
  · intro k
    by_cases e : k = .AccessType_NV2
    · subst k
      exact nv
    exact bigEndian_false_of_execInvW' h inv k
      (by cases k <;> first | rfl | contradiction)

end IsaWitness.Cycle.Proof.User.Translation
