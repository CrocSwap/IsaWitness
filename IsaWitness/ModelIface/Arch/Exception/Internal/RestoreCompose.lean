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

end IsaWitness.Std.Exception
