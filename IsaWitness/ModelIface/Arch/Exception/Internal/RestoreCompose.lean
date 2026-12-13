/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.RestoreCompose
import IsaWitness.ModelIface.Arch.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 footprint: composing small per-segment footprint frames into one (permutation, subset,
  transitivity). -/
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception
set_option autoImplicit false

theorem restore_append (A B : List Loc) (a r : ArmFull.Regs) :
    Footprint.restore (A ++ B) a r = Footprint.restore B a (Footprint.restore A a r) := by
  simp [Footprint.restore, List.foldl_append]

theorem restore_perm {A B : List Loc} (hp : A.Perm B) (hA : A.Pairwise Disj) (a r : ArmFull.Regs) :
    Footprint.restore A a r = Footprint.restore B a r := by
  induction hp generalizing r with
  | nil => rfl
  | cons x _ ih =>
    rw [restore_cons, restore_cons, ih (List.pairwise_cons.mp hA).2]
  | swap x y l =>
    have hyx : Disj y x := (List.pairwise_cons.mp hA).1 x (List.mem_cons_self ..)
    rw [restore_cons, restore_cons, restore_cons, restore_cons, copy_comm y x hyx.1]
  | trans h1 h2 ih1 ih2 =>
    have hsymm : ∀ {l l' : Loc}, Disj l l' → Disj l' l := fun h => ⟨h.2, h.1⟩
    rw [ih1 hA, ih2 ((h1.pairwise_iff hsymm).mp hA)]

theorem pairwise_overlap_of_disj {A : List Loc} (h : A.Pairwise Disj) :
    A.Pairwise (fun l l' => overlap l l' = false) := h.imp fun h => h.1

/-- A frame on a smaller footprint is a frame on a larger one. -/
theorem restore_mono (A : List Loc) (hAn : A.Nodup) : ∀ (B : List Loc), A ⊆ B → B.Pairwise Disj →
    ∀ (a b : ArmFull.Regs), Footprint.restore A a b = a → Footprint.restore B a b = a := by
  induction A with
  | nil => intro B _ hB a b h; simp [Footprint.restore] at h; subst h; exact restore_self B b
  | cons x A ih =>
    intro B hAB hB a b h
    have hx : x ∈ B := hAB (List.mem_cons_self ..)
    obtain ⟨hxA, hAn'⟩ := List.nodup_cons.mp hAn
    have hp := List.perm_cons_erase hx
    rw [restore_perm hp hB, restore_cons]
    rw [restore_cons] at h
    refine ih hAn' (B.erase x) ?_ ?_ a _ h
    · intro y hy
      have hyx : y ≠ x := fun e => hxA (e ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hAB (List.mem_cons_of_mem _ hy))
    · exact ((hp.pairwise_iff fun h => ⟨h.2, h.1⟩).mp hB).tail

theorem restore_trans {B : List Loc} (hB : B.Pairwise Disj) (a b c : ArmFull.Regs)
    (h1 : Footprint.restore B a b = a) (h2 : Footprint.restore B b c = b) : Footprint.restore B a c
        = a := by
  rw [← restore_restore B (pairwise_overlap_of_disj hB) a b c, h2, h1]

private theorem overlap_true {l m : Loc} (h : overlap l m = true) :
    l = m ∨ (∃ i, l = .z i ∧ m = .vlow i) ∨ (∃ i, l = .vlow i ∧ m = .z i) := by
  unfold overlap at h
  split at h
  · rename_i i j; exact Or.inr (Or.inl ⟨i, rfl, by rw [beq_iff_eq.mp h]⟩)
  · rename_i i j; exact Or.inr (Or.inr ⟨i, rfl, by rw [beq_iff_eq.mp h]⟩)
  · exact Or.inl (beq_iff_eq.mp h)

private theorem copy_comm_same (l m : Loc) (a r : ArmFull.Regs) :
    l.copy a (m.copy a r) = m.copy a (l.copy a r) := by
  cases hlm : overlap l m with
  | false => exact copy_comm l m hlm a a r
  | true =>
    rcases overlap_true hlm with rfl | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · rfl
    · simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set,
        vlow_merge_self]
    · simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set,
        vlow_merge_self]

private theorem restore_absorb_one (a : ArmFull.Regs) {l : Loc} :
    ∀ (B : Footprint), l ∈ B → ∀ r,
      Footprint.restore B a (l.copy a r) = Footprint.restore B a r := by
  intro B
  induction B with
  | nil => intro h; cases h
  | cons x B ih =>
    intro hl r
    rw [restore_cons, restore_cons]
    by_cases hx : l = x
    · subst hx; rw [copy_dst]
    · rw [copy_comm_same x l a r]
      exact ih ((List.mem_cons.mp hl).resolve_left hx) _

private theorem restore_absorb (a : ArmFull.Regs) (B : Footprint) :
    ∀ (A : Footprint), A ⊆ B → ∀ r,
      Footprint.restore B a (Footprint.restore A a r) = Footprint.restore B a r := by
  intro A
  induction A with
  | nil => intro _ r; rfl
  | cons x A ih =>
    intro h r
    rw [restore_cons, ih (fun y hy => h (List.mem_cons_of_mem _ hy)) (x.copy a r)]
    exact restore_absorb_one a B (h (List.mem_cons.mpr (Or.inl rfl))) r

/-- A frame on a smaller footprint is a frame on a larger one (no disjointness needed). -/
theorem restore_frame_mono {A B : Footprint} (h : A ⊆ B) {a b : ArmFull.Regs}
    (hA : Footprint.restore A a b = a) : Footprint.restore B a b = a := by
  rw [← restore_absorb a B A h b, hA]; exact restore_self B a

end IsaWitness.Std.Exception
