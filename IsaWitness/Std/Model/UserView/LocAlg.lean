/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.UserView.LocAlg.Defs
import all IsaWitness.Std.Model.UserView.LocAlg.Defs
public import IsaWitness.Std.Base.Schema

@[expose] public section

/-! # Location algebra: laws of `Loc.copy` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false

theorem vlow_merge_self {n : Nat} (m z : BitVec n) : (z &&& ~~~m) ||| (z &&& m) = z := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases z[j] <;> cases m[j] <;> rfl

theorem vlow_merge_dst {n : Nat} (m a b r : BitVec n) :
    (((r &&& ~~~m) ||| (b &&& m)) &&& ~~~m) ||| (a &&& m) = (r &&& ~~~m) ||| (a &&& m) := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases r[j] <;> cases m[j] <;> cases a[j] <;> cases b[j] <;> rfl

theorem vlow_merge_src {n : Nat} (m a b c : BitVec n) :
    (c &&& ~~~m) ||| (((b &&& ~~~m) ||| (a &&& m)) &&& m) = (c &&& ~~~m) ||| (a &&& m) := by
  ext j hj; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases c[j] <;> cases m[j] <;> cases a[j] <;> cases b[j] <;> rfl

theorem regmap_set_self {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) : RegMap.set f k (f k) = f := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

theorem regmap_set_set {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (a b : α) :
    RegMap.set (RegMap.set f k a) k b = RegMap.set f k b := by
  funext k'; simp only [RegMap.set]; split <;> simp_all

theorem regmap_set_get {κ α : Type} [DecidableEq κ] (f : RegMap κ α) (k : κ) (a : α) :
    RegMap.set f k a k = a := by
  simp [RegMap.set]

set_option maxHeartbeats 4000000 in
/-- Copying a location from a register file into itself changes nothing. -/
theorem copy_self (l : Loc) (r : Regs) : l.copy r r = r := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, vlow_merge_self]; simp
  | _ => simp [Loc.copy, regmap_set_self]

set_option maxHeartbeats 4000000 in
/-- A second copy of the same location overrides the first. -/
theorem copy_dst (l : Loc) (a b r : Regs) : l.copy a (l.copy b r) = l.copy a r := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, Vector.set_set, vlow_merge_dst]
  | _ => simp [Loc.copy, regmap_set_set]

set_option maxHeartbeats 4000000 in
/-- Copying `l` reads only `l` of the source. -/
theorem copy_src (l : Loc) (a b c : Regs) : l.copy (l.copy a b) c = l.copy a c := by
  cases l with
  | field f => cases f <;> rfl
  | pstate f => cases f <;> rfl
  | vlow i => simp only [Loc.copy, Fin.getElem_fin, Vector.getElem_set_self, vlow_merge_src]
  | _ => simp [Loc.copy, regmap_set_get]

theorem regmap_set_comm {κ α : Type} [DecidableEq κ] (f : RegMap κ α) {k k' : κ} (h : k ≠ k') (a b : α) :
    RegMap.set (RegMap.set f k a) k' b = RegMap.set (RegMap.set f k' b) k a := by
  funext x; simp only [RegMap.set]; split <;> split <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem copy_field_comm (f f₁ : RField)
    (h : overlap (.field f) (.field f₁) = false) (a b r : Regs) :
    (Loc.field f).copy a ((Loc.field f₁).copy b r) =
      (Loc.field f₁).copy b ((Loc.field f).copy a r) := by
  cases f <;> cases f₁ <;> first | rfl | (simp [overlap] at h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem copy_pstate_comm (f f₁ : PField)
    (h : overlap (.pstate f) (.pstate f₁) = false) (a b r : Regs) :
    (Loc.pstate f).copy a ((Loc.pstate f₁).copy b r) =
      (Loc.pstate f₁).copy b ((Loc.pstate f).copy a r) := by
  cases f <;> cases f₁ <;> first | rfl | (simp [overlap] at h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Copies of non-overlapping locations commute. -/
theorem copy_comm (l l' : Loc) (h : overlap l l' = false) (a b r : Regs) :
    l.copy a (l'.copy b r) = l'.copy b (l.copy a r) := by
  cases l with
  | field f =>
    cases l' with
    | field f' => exact copy_field_comm _ _ h a b r
    | _ => cases f <;> rfl
  | pstate f =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => exact copy_pstate_comm _ _ h a b r
    | nzcv => cases f <;> rfl
    | _ => rfl
  | nzcv =>
    cases l' with
    | field f' => cases f' <;> rfl
    | pstate f' => cases f' <;> rfl
    | nzcv => simp [overlap] at h
    | _ => rfl
  | _ =>
    cases l' with
    | field f' => cases f' <;> rfl
    | _ =>
      first
      | rfl
      | (simp [overlap] at h
         simp only [Loc.copy, Fin.getElem_fin]
         congr 1
         first
         | exact regmap_set_comm _ h _ _
         | exact regmap_set_comm _ (Ne.symm h) _ _
         | (try simp only [Vector.getElem_set_ne, ne_eq, Fin.val_inj, h, Ne.symm h, not_false_eq_true]
            first
            | exact Vector.set_comm _ _ (Fin.val_ne_of_ne h)
            | exact Vector.set_comm _ _ (Fin.val_ne_of_ne (Ne.symm h))))

theorem agreeAt_symm {l : Loc} {a b : Regs} (h : AgreeAt l a b) : AgreeAt l b a := by
  unfold AgreeAt at *; rw [← h, copy_src, copy_self]

theorem agreeAt_trans {l : Loc} {a b c : Regs} (h1 : AgreeAt l a b) (h2 : AgreeAt l b c) : AgreeAt l a c := by
  unfold AgreeAt at *; rw [← copy_src l a b c, h1, h2]

theorem agreeAt_z_vlow {i : Fin 32} {a b : Regs} (h : AgreeAt (.z i) a b) : AgreeAt (.vlow i) a b := by
  unfold AgreeAt at *
  have hz : a._Z[i] = b._Z[i] := by
    have := congrArg (fun r : Regs => r._Z[i]) h
    simpa [Loc.copy] using this
  have hs := congrArg (fun r : Regs => r) h
  simp only [Loc.copy, Fin.getElem_fin] at hz ⊢
  rw [hz, vlow_merge_self]
  simpa [Loc.copy] using h

/-! ## Frames and restore -/

theorem copy_restore_comm {l : Loc} {fp : List Loc} (hd : ∀ l' ∈ fp, overlap l l' = false) (x a y : Regs) :
    l.copy x (Footprint.restore fp a y) = Footprint.restore fp a (l.copy x y) := by
  induction fp generalizing y with
  | nil => rfl
  | cons l' fp ih =>
    simp only [Footprint.restore, List.foldl] at ih ⊢
    rw [ih (fun l'' h => hd l'' (List.mem_cons_of_mem _ h)), copy_comm l l' (hd l' List.mem_cons_self)]

/-- A framed update leaves every location disjoint from its footprint unchanged. -/
theorem frames_unchanged {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g) {l : Loc}
    (hd : ∀ l' ∈ fp, overlap l l' = false) (r : Regs) : AgreeAt l (g r) r := by
  unfold AgreeAt
  have h := fr r
  calc l.copy (g r) r = l.copy (g r) (Footprint.restore fp r (g r)) := by rw [h]
    _ = Footprint.restore fp r (l.copy (g r) (g r)) := copy_restore_comm hd _ _ _
    _ = r := by rw [copy_self, h]

/-- Agreement on `V` survives framed updates whose footprints agree. -/
theorem agree_frame {fp V W : List Loc} (hW : ∀ l ∈ fp, l ∈ W) (hov : OverlapOK V W) {g g' : Regs → Regs}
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
