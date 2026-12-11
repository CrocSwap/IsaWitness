/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartStmts
public import IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import IsaWitness.Std.Model.UserView.LocAlg

/-! # Bridge: the signed `PartTaken` implies the declared-footprint `PartTakenDecl` (decision 109)

A register frame on a footprint is a frame on any larger footprint (`restore_frame_mono`; no disjointness or
duplicate-freeness needed, because every copy reads the same source), so `ExceptionOutcomeTaken` is monotone in its
extra footprint, and `takenWrites ws ⊆ ws`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem overlap_true {l m : Loc} (h : overlap l m = true) :
    l = m ∨ (∃ i, l = .z i ∧ m = .vlow i) ∨ (∃ i, l = .vlow i ∧ m = .z i) := by
  unfold overlap at h
  split at h
  · rename_i i j; exact Or.inr (Or.inl ⟨i, rfl, by rw [beq_iff_eq.mp h]⟩)
  · rename_i i j; exact Or.inr (Or.inr ⟨i, rfl, by rw [beq_iff_eq.mp h]⟩)
  · exact Or.inl (beq_iff_eq.mp h)

set_option maxHeartbeats 4000000 in
/-- Two copies from the same source commute, overlapping or not. -/
private theorem copy_comm_same (l m : Loc) (a r : Regs) : l.copy a (m.copy a r) = m.copy a (l.copy a r) := by
  cases hlm : overlap l m with
  | false => exact copy_comm l m hlm a a r
  | true =>
    rcases overlap_true hlm with rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rfl
    · simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set, vlow_merge_self]
    · simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set, vlow_merge_self]

private theorem restore_cons' (x : Loc) (B : Footprint) (a r : Regs) :
    Footprint.restore (x :: B) a r = Footprint.restore B a (x.copy a r) := rfl

private theorem restore_self' (B : Footprint) (a : Regs) : Footprint.restore B a a = a := by
  induction B with
  | nil => rfl
  | cons x B ih => rw [restore_cons', copy_self, ih]

private theorem restore_absorb_one (a : Regs) {l : Loc} :
    ∀ (B : Footprint), l ∈ B → ∀ r, Footprint.restore B a (l.copy a r) = Footprint.restore B a r := by
  intro B
  induction B with
  | nil => intro h; cases h
  | cons x B ih =>
    intro hl r
    rw [restore_cons', restore_cons']
    by_cases hx : l = x
    · subst hx; rw [copy_dst]
    · rw [copy_comm_same x l a r]
      exact ih ((List.mem_cons.mp hl).resolve_left hx) _

private theorem restore_absorb (a : Regs) (B : Footprint) :
    ∀ (A : Footprint), A ⊆ B → ∀ r, Footprint.restore B a (Footprint.restore A a r) = Footprint.restore B a r := by
  intro A
  induction A with
  | nil => intro _ r; rfl
  | cons x A ih =>
    intro h r
    rw [restore_cons', ih (fun y hy => h (List.mem_cons_of_mem _ hy)) (x.copy a r)]
    exact restore_absorb_one a B (h (List.mem_cons.mpr (Or.inl rfl))) r

public section

/-- A frame on a smaller footprint is a frame on a larger one (no disjointness needed). -/
theorem restore_frame_mono {A B : Footprint} (h : A ⊆ B) {a b : Regs}
    (hA : Footprint.restore A a b = a) : Footprint.restore B a b = a := by
  rw [← restore_absorb a B A h b, hA]; exact restore_self' B a

private theorem append_subset_append_right {α : Type} {X Y Y' : List α} (h : Y ⊆ Y') : X ++ Y ⊆ X ++ Y' :=
  fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append.mpr (Or.inl h1)
    · exact List.mem_append.mpr (Or.inr (h h2))

/-- `ExceptionOutcomeTaken` is monotone in its extra footprint. -/
theorem exceptionOutcomeTaken_mono {E E' : Footprint} (hE : E ⊆ E') {cls : ExceptionClass} {s t : State} :
    ExceptionOutcomeTaken E cls s t → ExceptionOutcomeTaken E' cls s t := by
  rintro ⟨el, rec, ret, off, h1, h2, h3, ⟨q, d, r1, r2, r3, r4, r5, r6, r7, r8⟩, h5⟩
  refine ⟨el, rec, ret, off, h1, h2, h3, ⟨q, d, r1, r2, r3, r4, r5, r6, restore_frame_mono ?_ r7, r8⟩, h5⟩
  exact append_subset_append_right (append_subset_append_right (append_subset_append_right hE))

/-- **Decision 109 bridge.** The signed `PartTaken` (receipt footprint `takenWrites`) implies `PartTakenDecl`
(the form's full declared writes). -/
theorem partTakenDecl_of_partTaken (h : PartTaken) : PartTakenDecl := by
  intro real _ _ inv s c acc H sF sX sExec drawn w d cs hR hE tE hrun hel
  obtain ⟨t, cls, hout, hs, he⟩ := h real inv s c acc H sF sX sExec drawn w d cs hR hE tE hrun hel
  refine ⟨t, cls, exceptionOutcomeTaken_mono (fun x hx => ?_) hout, hs, he⟩
  rcases List.mem_append.mp hx with h1 | h2
  · rcases List.mem_append.mp h1 with h3 | h4
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_filter.mp h3).1)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h4)))
  · exact List.mem_append.mpr (Or.inr h2)

end

end IsaWitness.Std.Cycle.Proof
