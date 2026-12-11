/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangeFoldDown.Defs
import all IsaWitness.Std.Kit.RangeFoldDown.Defs
public import IsaWitness.Std.Kit.RangeFold

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.RangeFold

theorem mem_downBounds (low count : Nat) (i : Int) :
    i ∈ downBounds low count ↔ (low : Int) ≤ i ∧ i < (low : Int) + (count : Int) := by
  change ((if (-1 : Int) > 0 then _ else (low : Int) ≤ i ∧ i ≤ (low : Int) + (count : Int) - 1) ∧
    (i - ((low : Int) + (count : Int) - 1)) % (-1) = 0) ↔ _
  simp only [show ¬ ((-1 : Int) > 0) by decide, ↓reduceIte, Int.emod_neg, Int.emod_one, and_true]
  omega

-- CORE: the descending interval has exactly count iterations, in reverse list order.
theorem runDown {β : Type} (low count : Nat) (f : Int → β → SailM (ForInStep β)) (step : Nat → β → β)
    (ok : ∀ i : Nat, low ≤ i → i < low + count → ∀ b s, f i b s = .ok (.yield (step i b)) s)
    (init : β) (s : State) :
    (forIn (m := SailM) (downBounds low count) init f) s =
      .ok (((List.range count).reverse.map (fun i => low + i)).foldl (fun b i => step i b) init) s := by
  have aux (remaining : Nat) (h : remaining ≤ count) (b : β) (i : Int)
      (start : i = (low : Int) + (remaining : Int) - 1)
      (modular : (i - (downBounds low count).start) % (downBounds low count).step = 0) :
      IntRange.forIn'.loop (downBounds low count) (fun j _ v => f j v) b i modular s =
        .ok (((List.range remaining).reverse.map (fun i => low + i)).foldl (fun b i => step i b) b) s := by
    induction remaining generalizing b i with
    | zero =>
      have hm : ¬ i ∈ downBounds low count := by rw [mem_downBounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hm]
      rfl
    | succ n ih =>
      have hm : i ∈ downBounds low count := by rw [mem_downBounds]; omega
      have he : i = ((low + n : Nat) : Int) := by omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, he, ok (low + n) (by omega) (by omega), List.range_succ,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldl_cons]
      exact ih (by omega) (step (low + n) b) _ (by simp [downBounds]; omega) (by simp [downBounds])
  exact aux count (Nat.le_refl _) init _ rfl (by simp [downBounds])

end IsaWitness.Std.RangeFold
