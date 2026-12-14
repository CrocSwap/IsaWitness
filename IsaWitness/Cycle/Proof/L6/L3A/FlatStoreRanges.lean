/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.FlatAccessDefs

@[expose] public section

/-! # L6 Lane L3A (M5): `FlatStoreRanges` — contiguous increasing store ranges & nodup -/

namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

/-- Contiguous store accesses with byte widths `ns` starting at `start`. -/
def storeRanges (start : Nat) : List Nat → List (Bool × BitVec 64 × Nat)
  | [] => []
  | n :: ns => (true, BitVec.ofNat 64 start, n) :: storeRanges (start + n) ns

theorem storeRanges_increasing {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2 ^ 64) :
    IncreasingStores (storeRanges start ns) ∧
    ∀ a ∈ storeRanges start ns, start ≤ a.2.1.toNat := by
  induction ns generalizing start with
  | nil => simp [IncreasingStores, storeRanges]
  | cons n ns ih =>
    rw [List.sum_cons] at fit
    have hn := pos n List.mem_cons_self
    have hv : (BitVec.ofNat 64 start).toNat = start := Nat.mod_eq_of_lt (by omega)
    obtain ⟨⟨hb, hp⟩, hl⟩ := ih (start := start + n)
      (fun x hx => pos x (List.mem_cons_of_mem _ hx)) (by omega)
    rw [storeRanges]
    refine ⟨⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩, ?_⟩
    · intro a ha hw
      rcases List.mem_cons.mp ha with rfl | ha
      · change (BitVec.ofNat 64 start).toNat + n ≤ 2 ^ 64; omega
      · exact hb a ha hw
    · intro a ha _ _
      change (BitVec.ofNat 64 start).toNat + n ≤ a.2.1.toNat
      rw [hv]; exact hl a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_of_eq hv.symm
      · exact Nat.le_trans (Nat.le_add_right _ _) (hl a ha)

theorem storeRanges_separated {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2 ^ 64) (n : Nat) (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes (storeRanges start ns)).take n →
    (true, q) ∉ (flatAccessBytes (storeRanges start ns)).drop n :=
  (storeRanges_increasing pos fit).1.separated n q

theorem storeRanges_length (start : Nat) (ns : List Nat) :
    (flatAccessBytes (storeRanges start ns)).length = ns.sum := by
  induction ns generalizing start with
  | nil => rfl
  | cons n ns ih =>
    simp only [storeRanges, flatAccessBytes, List.flatMap_cons, List.length_append,
      List.length_map, List.length_range, List.sum_cons]
    exact congrArg (n + ·) (ih (start + n))

theorem storeRanges_index (start : Nat) (ns : List Nat) (i : Nat) (hi : i < ns.sum) :
    (flatAccessBytes (storeRanges start ns))[i]? = some (true, BitVec.ofNat 64 (start + i)) := by
  induction ns generalizing start i with
  | nil => simp at hi
  | cons n ns ih =>
    simp only [storeRanges, flatAccessBytes, List.flatMap_cons]
    by_cases h : i < n
    · rw [List.getElem?_append_left (by simp [h])]
      simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, true_and]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      exact (Nat.add_mod start i (2 ^ 64)).symm
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [List.sum_cons] at hi
      have hrec := ih (start + n) (i - n) (by omega)
      have heq : start + n + (i - n) = start + i := by omega
      rw [heq] at hrec
      exact hrec

theorem storeRanges_nodup (start : Nat) (ns : List Nat) (fit : start + ns.sum ≤ 2 ^ 64) :
    (flatAccessBytes (storeRanges start ns)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij h
  have hl := storeRanges_length start ns
  have ei := (List.getElem?_eq_getElem hi).symm.trans (storeRanges_index start ns i (by omega))
  have ej := (List.getElem?_eq_getElem hj).symm.trans (storeRanges_index start ns j (by omega))
  rw [h] at ei
  have e := Option.some.inj (ei.symm.trans ej)
  have h2 := congrArg (fun x : Bool × BitVec 64 => x.2.toNat) e
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  omega

end IsaWitness.Cycle.Proof.L6.L3A
