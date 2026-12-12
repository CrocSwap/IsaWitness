/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutContiguous

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- Contiguous accesses, with widths in bytes. -/
def storeRanges (start : Nat) : List Nat → List (Bool × BitVec 64 × Nat)
  | [] => []
  | n :: ns => (true, BitVec.ofNat 64 start, n) :: storeRanges (start + n) ns

theorem storeRanges_increasing {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2^64) :
    IncreasingStores (storeRanges start ns) ∧
    ∀ a ∈ storeRanges start ns, start ≤ a.2.1.toNat := by
  induction ns generalizing start with
  | nil => simp [IncreasingStores, storeRanges]
  | cons n ns ih =>
    rw [List.sum_cons] at fit
    have hn := pos n List.mem_cons_self
    have hv : (BitVec.ofNat 64 start).toNat = start :=
      Nat.mod_eq_of_lt (by omega)
    obtain ⟨⟨hb, hp⟩, hl⟩ := ih (start := start + n)
      (fun x hx => pos x (List.mem_cons_of_mem _ hx)) (by omega)
    rw [storeRanges]
    refine ⟨⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩, ?_⟩
    · intro a ha hw
      rcases List.mem_cons.mp ha with rfl | ha
      · change (BitVec.ofNat 64 start).toNat + n ≤ 2^64
        omega
      exact hb a ha hw
    · intro a ha _ _
      change (BitVec.ofNat 64 start).toNat + n ≤ a.2.1.toNat
      rw [hv]
      exact hl a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_of_eq hv.symm
      exact Nat.le_trans (Nat.le_add_right _ _) (hl a ha)

theorem storeRanges_separated {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2^64) (n : Nat) (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes (storeRanges start ns)).take n →
    (true, q) ∉ (flatAccessBytes (storeRanges start ns)).drop n :=
  (storeRanges_increasing pos fit).1.separated n q


end
end IsaWitness.Std.Leak

