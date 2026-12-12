/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutSeparated

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

/-- Only writes must be ordered. Arbitrary reads may intervene. -/
def IncreasingStores (L : List (Bool × BitVec 64 × Nat)) : Prop :=
  (∀ a ∈ L, a.1 = true → a.2.1.toNat + a.2.2 ≤ 2^64) ∧
  L.Pairwise (fun a b => a.1 = true → b.1 = true → a.2.1.toNat + a.2.2 ≤ b.2.1.toNat)

private theorem offset {v : BitVec 64} {n i : Nat} (h : v.toNat + n ≤ 2^64) (hi : i < n) :
    (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem IncreasingStores.bytes {L} (h : IncreasingStores L) :
    (flatAccessBytes L).Pairwise (fun a b => a.1 = true → b.1 = true → a.2.toNat < b.2.toNat) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj lt hw _
    change (a.2.1 + BitVec.ofNat 64 i).toNat < (a.2.1 + BitVec.ofNat 64 j).toNat
    rw [offset (h.1 a ha hw) (List.mem_range.mp hi), offset (h.1 a ha hw) (List.mem_range.mp hj)]
    omega
  · refine h.2.imp_of_mem ?_
    intro a b ha hb ab x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    intro hw hw'
    have lt := List.mem_range.mp hi
    have bound := ab hw hw'
    change (a.2.1 + BitVec.ofNat 64 i).toNat < (b.2.1 + BitVec.ofNat 64 j).toNat
    rw [offset (h.1 a ha hw) lt, offset (h.1 b hb hw') (List.mem_range.mp hj)]
    omega

theorem IncreasingStores.separated {L} (h : IncreasingStores L) (n : Nat) (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes L).take n → (true, q) ∉ (flatAccessBytes L).drop n := by
  have hp := h.bytes
  rw [← List.take_append_drop n (flatAccessBytes L), List.pairwise_append] at hp
  intro hl hr
  exact Nat.lt_irrefl _ (hp.2.2 _ hl _ hr rfl rfl)

end
end IsaWitness.Std.Leak

