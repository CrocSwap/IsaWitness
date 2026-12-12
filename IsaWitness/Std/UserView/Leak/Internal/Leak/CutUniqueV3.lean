/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs

/-! # D369/A46: uniqueness of the cut point

At fixed endpoints `s t`, the byte clause of a cut fixes the set of performed bytes, `(accBytes L).take n`. In a
nonrepeating byte list, two prefixes with the same members have the same length (`take_len_unique`). So the cut
point is unique (`MemFaultCut.cut_unique`, `MemFaultCutV3.cut_unique`), and so are the committed write addresses
(`..._writes_unique`). In particular, two strict abort cuts at the same endpoints agree. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

private theorem take_len_le {α : Type} {l : List α} (nd : l.Nodup) {n m : Nat} (hm : m ≤ l.length) (lt : n < m)
    (h : ∀ b, b ∈ l.take m → b ∈ l.take n) : False := by
  have hn : n < l.length := by omega
  have inTake : l[n] ∈ l.take m := List.mem_take_iff_getElem.mpr ⟨n, by omega, rfl⟩
  have inDrop : l[n] ∈ l.drop n := List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
  have nd' := nd
  rw [← List.take_append_drop n l, List.nodup_append] at nd'
  exact nd'.2.2 _ (h _ inTake) _ inDrop rfl

/-- In a nonrepeating list, prefixes with the same members have the same length. -/
theorem take_len_unique {α : Type} {l : List α} (nd : l.Nodup) {n m : Nat} (hn : n ≤ l.length)
    (hm : m ≤ l.length) (h : ∀ b, b ∈ l.take n ↔ b ∈ l.take m) : n = m := by
  rcases Nat.lt_trichotomy n m with lt | eq | gt
  · exact (take_len_le nd hm lt fun b hb => (h b).2 hb).elim
  · exact eq
  · exact (take_len_le nd hn gt fun b hb => (h b).1 hb).elim

theorem MemFaultCut.cut_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCut s t L n W) (h2 : MemFaultCut s t L m V) : n = m :=
  take_len_unique nd h1.len h2.len fun b => (h1.bytes b).symm.trans (h2.bytes b)

theorem MemFaultCut.writes_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCut s t L n W) (h2 : MemFaultCut s t L m V) :
    W.map (fun w => some w.1.toNat) = V.map (fun w => some w.1.toNat) := by
  rw [h1.order, h2.order, h1.cut_unique nd h2]

/-- **V3 cut point uniqueness.** -/
theorem MemFaultCutV3.cut_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCutV3 s t L n W) (h2 : MemFaultCutV3 s t L m V) : n = m :=
  take_len_unique nd h1.1.len h2.1.len fun b => (h1.2 b).symm.trans (h2.2 b)

theorem MemFaultCutV3.writes_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCutV3 s t L n W) (h2 : MemFaultCutV3 s t L m V) :
    W.map (fun w => some w.1.toNat) = V.map (fun w => some w.1.toNat) :=
  h1.1.writes_unique nd h2.1

/-- A V3 cut against a completed V3 cut at the same endpoints is completed. -/
theorem MemFaultCutV3.full_of_done {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h : MemFaultCutV3 s t L n W) (d : MemFaultCutV3 s t L (accBytes L).length V) :
    n = (accBytes L).length :=
  h.cut_unique nd d

/-- No strict V3 abort cut and completed V3 cut share endpoints. -/
theorem MemFaultCutV3.not_abort_and_done {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h : MemFaultCutV3 s t L n W) (lt : n < (accBytes L).length)
    (d : MemFaultCutV3 s t L (accBytes L).length V) : False := by
  have := h.full_of_done nd d
  omega

end
end IsaWitness.Std.Leak
