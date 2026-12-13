/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false


theorem agreeAt_symm {l : Loc} {a b : Regs} (h : AgreeAt l a b) : AgreeAt l b a := by
  unfold AgreeAt at *; rw [← h, copy_src, copy_self]

theorem agreeAt_trans {l : Loc} {a b c : Regs} (h1 : AgreeAt l a b) (h2 : AgreeAt l b c) : AgreeAt l
    a c := by
  unfold AgreeAt at *; rw [← copy_src l a b c, h1, h2]

theorem agreeAt_z_vlow {i : Fin 32} {a b : Regs} (h : AgreeAt (.z i) a b) : AgreeAt (.vlow i) a
    b := by
  unfold AgreeAt at *
  have hz : a._Z[i] = b._Z[i] := by
    have := congrArg (fun r : Regs => r._Z[i]) h
    simpa [Loc.copy] using this
  have hs := congrArg (fun r : Regs => r) h
  simp only [Loc.copy, Fin.getElem_fin] at hz ⊢
  rw [hz, vlow_merge_self]
  simpa [Loc.copy] using h

/-! ## Frames and restore -/

theorem copy_restore_comm {l : Loc} {fp : List Loc} (hd : ∀ l' ∈ fp, overlap l l' = false)
    (x a y : Regs) :
    l.copy x (Footprint.restore fp a y) = Footprint.restore fp a (l.copy x y) := by
  induction fp generalizing y with
  | nil => rfl
  | cons l' fp ih =>
    simp only [Footprint.restore, List.foldl] at ih ⊢
    rw [ih (fun l'' h => hd l'' (List.mem_cons_of_mem _ h)), copy_comm l l'
                           (hd l' List.mem_cons_self)]

/-- A framed update leaves every location disjoint from its footprint unchanged. -/
theorem frames_unchanged {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g) {l : Loc}
    (hd : ∀ l' ∈ fp, overlap l l' = false) (r : Regs) : AgreeAt l (g r) r := by
  unfold AgreeAt
  have h := fr r
  calc l.copy (g r) r = l.copy (g r) (Footprint.restore fp r (g r)) := by rw [h]
    _ = Footprint.restore fp r (l.copy (g r) (g r)) := copy_restore_comm hd _ _ _
    _ = r := by rw [copy_self, h]

/-- Agreement on `V` survives framed updates whose footprints agree. -/
theorem agree_frame {fp V W : List Loc} (hW : ∀ l ∈ fp, l ∈ W) (hov : OverlapOK V W)
    {g g' : Regs → Regs}
    (fr : Footprint.Frames fp g) (fr' : Footprint.Frames fp g') {r r' : Regs} (ha : Agree V r r')
    (hfp : Agree fp (g r) (g' r')) : Agree V (g r) (g' r') := by
  intro l hl
  by_cases hx : ∃ l' ∈ fp, overlap l l' = true
  · obtain ⟨l', hl', ho⟩ := hx
    rcases hov l hl l' (hW l' hl') ho with rfl | ⟨i, rfl, rfl⟩
    · exact hfp l hl'
    · exact agreeAt_z_vlow (hfp _ hl')
  · have hd : ∀ l' ∈ fp, overlap l l' = false := fun l' h => by
      cases e : overlap l l'
      · rfl
      · exact absurd ⟨l', h, e⟩ hx
    exact agreeAt_trans (agreeAt_trans (frames_unchanged fr hd r) (ha l hl))
      (agreeAt_symm (frames_unchanged fr' hd r'))


end IsaWitness.Std.UserView.LocAlg
