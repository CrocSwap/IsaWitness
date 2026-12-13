/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.RangeFold.Defs
import IsaWitness.ModelIface.Core.P.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.P.Base.Regs.GPR

public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.RangeFold

theorem mem_bounds {n : Nat} {i : Int} : i ∈ bounds n ↔ 0 ≤ i ∧ i < (n : Int) := by
  change (if (1 : Int) > 0 then 0 ≤ i ∧ i ≤ (n : Int) - 1 else _) ∧ (i - 0) % 1 = 0 ↔ _
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte, Int.emod_one, and_true]
  omega


theorem mem_boundsFrom {first size : Nat} {i : Int} :
    i ∈ boundsFrom first size ↔ (first : Int) ≤ i ∧ i < (first : Int) + size := by
  change (if (1 : Int) > 0 then (first : Int) ≤ i ∧ i ≤ (first : Int) + size - 1 else _) ∧
    (i - (first : Int)) % 1 = 0 ↔ _
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte, Int.emod_one, and_true]
  omega

-- CORE: an inclusive Sail loop over a shifted range equals its finite left fold.
theorem runFrom {β : Type} (first size : Nat) (body : Int → β → SailM (ForInStep β))
    (step : Nat → β → β)
    (ok : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b s,
      body i b s = .ok (.yield (step i b)) s) (init : β) (s : State) :
    (forIn (m := SailM) (boundsFrom first size) init body) s =
      .ok ((List.range' first size).foldl (fun b i => step i b) init) s := by
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β) (modular : (↑start - (boundsFrom first size).start) % (boundsFrom first size).step =
          0) :
      IntRange.forIn'.loop (boundsFrom first size) (fun i _ b => body i b) b start modular s =
        .ok ((List.range' start remaining).foldl (fun b i => step i b) b) s := by
    induction remaining generalizing start b with
    | zero =>
      have hn : ¬ (start : Int) ∈ boundsFrom first size := by rw [mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have hend : start < first + size := by omega
      have hm : (start : Int) ∈ boundsFrom first size := mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, ok start hs hend, List.range'_succ, List.foldl_cons]
      have next : (start + 1 : Nat) + k = first + size := by omega
      exact ih (start + 1) (by omega) next (step start b) (by simp [boundsFrom])
  exact aux size first (Nat.le_refl first) rfl init (by simp [boundsFrom])


/-- The zero-based specialization used by existing instruction forms. -/
theorem run {β : Type} (n : Nat) (f : Int → β → SailM (ForInStep β)) (step : Nat → β → β)
    (ok : ∀ (i : Nat), i < n → ∀ b s, f i b s = .ok (.yield (step i b)) s) (init : β) (s : State) :
    (forIn (m := SailM) (bounds n) init f) s = .ok ((List.range' 0 n).foldl (fun b i => step i b)
        init) s := by
  have same : boundsFrom 0 n = bounds n := by simp [boundsFrom, bounds]
  rw [← same]
  exact runFrom 0 n f step (fun i _ hi => ok i (by simpa using hi)) init s

-- CORE: relate a Sail loop's checked accumulator to a bounded pure accumulator at every iteration.
theorem runIndexed {β γ : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : γ → Nat → γ) (embed : Nat → γ → β)
    (init : γ) (s : State)
    (ok : ∀ (i : Nat), i < n → ∀ c, body i (embed i c) s = .ok (.yield (embed (i + 1) (step c i)))
        s) :
    (forIn (m := SailM) (bounds n) (embed 0 init) body) s =
      .ok (embed n ((List.range' 0 n).foldl step init)) s := by
  have aux (remaining start : Nat) (h : start + remaining = n) (c : γ)
      (modular : (↑start - (bounds n).start) % (bounds n).step = 0) :
      IntRange.forIn'.loop (bounds n) (fun i _ b => body i b) (embed start c) start modular s =
        .ok (embed n ((List.range' start remaining).foldl step c)) s := by
    induction remaining generalizing start c with
    | zero =>
      have outside : ¬ (start : Int) ∈ bounds n := by rw [mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = n := by omega
      rw [atEnd]
      rfl
    | succ k ih =>
      have inside : start < n := by omega
      have mem : (start : Int) ∈ bounds n := mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      simp only [bind, EStateM.bind, ok start inside, List.range'_succ, List.foldl_cons]
      exact ih (start + 1) (by omega) (step c start) (by simp [bounds])
  exact aux n 0 (Nat.zero_add n) init (by simp [bounds])

-- CORE: relate a Sail loop's checked accumulator to a bounded pure accumulator at every iteration.
theorem runRelated {β γ : Type} (n : Nat) (body : Int → β → SailM (ForInStep β))
    (step : γ → Nat → γ) (embed : γ → β)
    (init : γ) (s : State)
    (ok : ∀ (i : Nat), i < n → ∀ c, body i (embed c) s = .ok (.yield (embed (step c i))) s) :
    (forIn (m := SailM) (bounds n) (embed init) body) s =
      .ok (embed ((List.range' 0 n).foldl step init)) s :=
  runIndexed n body step (fun _ => embed) init s ok

end IsaWitness.Std.RangeFold
