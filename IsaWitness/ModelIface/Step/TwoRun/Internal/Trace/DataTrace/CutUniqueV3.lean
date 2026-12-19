/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem take_len_le {α : Type} {l : List α} (nd : l.Nodup) {n m : Nat} (hm : m ≤ l.length)
  (lt : n < m)
    (h : ∀ b, b ∈ l.take m → b ∈ l.take n) : False := by
  have hn : n < l.length := by omega
  have inTake : l[n] ∈ l.take m := List.mem_take_iff_getElem.mpr ⟨n, by omega, rfl⟩
  have inDrop : l[n] ∈ l.drop n := List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩
  have nd' := nd
  rw [← List.take_append_drop n l, List.nodup_append] at nd'
  exact nd'.2.2 _ (h _ inTake) _ inDrop rfl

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

theorem MemFaultCutV3.cut_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCutV3 s t L n W) (h2 : MemFaultCutV3 s t L m V) : n = m :=
  take_len_unique nd h1.1.len h2.1.len fun b => (h1.2 b).symm.trans (h2.2 b)

theorem MemFaultCutV3.writes_unique {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h1 : MemFaultCutV3 s t L n W) (h2 : MemFaultCutV3 s t L m V) :
    W.map (fun w => some w.1.toNat) = V.map (fun w => some w.1.toNat) :=
  h1.1.writes_unique nd h2.1

theorem MemFaultCutV3.full_of_done {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h : MemFaultCutV3 s t L n W) (d : MemFaultCutV3 s t L (accBytes L).length V) :
    n = (accBytes L).length :=
  h.cut_unique nd d

theorem MemFaultCutV3.not_abort_and_done {s t : State} {L : List (Bool × BitVec 64 × Nat)} {n : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (nd : (accBytes L).Nodup)
    (h : MemFaultCutV3 s t L n W) (lt : n < (accBytes L).length)
    (d : MemFaultCutV3 s t L (accBytes L).length V) : False := by
  have := h.full_of_done nd d
  omega

end IsaWitness.Std.Leak
