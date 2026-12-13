/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.SveRestore
import IsaWitness.ModelIface.Arch.Exception.Defs.SveRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 footprint: restoring every Z / P element (and FFR, ZA) replaces those whole fields. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

open IsaWitness.Std

theorem foldl_set_getElem {α : Type} {n : Nat} (w : Vector α n) (l : List (Fin n)) (v : Vector α n)
    (k : Fin n) :
    (l.foldl (fun v (i : Fin n) => v.set i w[i]) v)[k] = if k ∈ l then w[k] else v[k] := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    by_cases hk : k ∈ l
    · simp [hk]
    · by_cases ha : a = k
      · subst ha; simp [hk]
      · have : (a : Nat) ≠ k := fun h => ha (Fin.ext h)
        simp [hk, ha, Ne.symm ha, Vector.getElem_set, this]

theorem foldl_set_all {α : Type} {n : Nat} (w v : Vector α n) :
    (List.finRange n).foldl (fun v (i : Fin n) => v.set i w[i]) v = w := by
  ext k hk
  have := foldl_set_getElem w (List.finRange n) v ⟨k, hk⟩
  simpa [List.mem_finRange] using this

theorem restore_zs (l : List (Fin 32)) (D r : Regs) :
    Footprint.restore (l.map Loc.z) D r =
        { r with _Z := l.foldl (fun v (i : Fin 32) => v.set i D._Z[i]) r._Z } := by
  induction l generalizing r with
  | nil => simp [Footprint.restore]
  | cons a l ih =>
    simp only [List.map_cons, Footprint.restore, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [Loc.copy]

theorem restore_ps (l : List (Fin 16)) (D r : Regs) :
    Footprint.restore (l.map Loc.p) D r =
        { r with _P := l.foldl (fun v (i : Fin 16) => v.set i D._P[i]) r._P } := by
  induction l generalizing r with
  | nil => simp [Footprint.restore]
  | cons a l ih =>
    simp only [List.map_cons, Footprint.restore, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [Loc.copy]

theorem restore_sve (D r : Regs) :
    Footprint.restore sveFp D r = { r with _Z := D._Z, _P := D._P, _FFR := D._FFR, _ZA := D._ZA } :=
        by
  simp only [sveFp, restore_append, restore_zs, restore_ps, foldl_set_all]
  simp [Footprint.restore, Loc.copy]

end IsaWitness.Std.Exception
