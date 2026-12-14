/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section

/-! # L6 Lane L3A (M5): `FlatAccessDefs` — flat access byte list & `IncreasingStores` -/

namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

/-- Expand a list of `(isWrite, baseVA, width)` accesses into byte-level `(isWrite, va)` pairs. -/
def flatAccessBytes (L : List (Bool × BitVec 64 × Nat)) : List (Bool × BitVec 64) :=
  L.flatMap fun a => (List.range a.2.2).map fun i => (a.1, a.2.1 + BitVec.ofNat 64 i)

/-- Every store in `L` fits below `2^64` and earlier stores lie below later ones. -/
def IncreasingStores (L : List (Bool × BitVec 64 × Nat)) : Prop :=
  (∀ a ∈ L, a.1 = true → a.2.1.toNat + a.2.2 ≤ 2 ^ 64) ∧
  L.Pairwise fun a b => a.1 = true → b.1 = true → a.2.1.toNat + a.2.2 ≤ b.2.1.toNat

private theorem store_byte_toNat {a : BitVec 64} {n i : Nat}
    (hfit : a.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem IncreasingStores.nodup_writes {L : List (Bool × BitVec 64 × Nat)}
    (h : IncreasingStores L) :
    ((flatAccessBytes L).filter (fun p => p.1)).Nodup := by
  induction L with
  | nil => simp [flatAccessBytes]
  | cons a L ih =>
    obtain ⟨hfit, hpw⟩ := h
    rw [List.pairwise_cons] at hpw
    have hrest : IncreasingStores L :=
      ⟨fun x hx => hfit x (List.mem_cons_of_mem a hx), hpw.2⟩
    have hih := ih hrest
    simp only [flatAccessBytes, List.flatMap_cons, List.filter_append]
    rw [List.nodup_append]
    refine ⟨?_, hih, ?_⟩
    · cases ha : a.1 with
      | false =>
        have : ((List.range a.2.2).map (fun i => (false, a.2.1 + BitVec.ofNat 64 i))).filter
            (fun p => p.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨_, _, rfl⟩ := hx
          simp
        rw [this]; exact List.nodup_nil
      | true =>
        have hfa := hfit a (List.mem_cons_self ..) ha
        have hfilt : ((List.range a.2.2).map (fun i => (true, a.2.1 + BitVec.ofNat 64 i))).filter
            (fun p => p.1) =
            (List.range a.2.2).map (fun i => (true, a.2.1 + BitVec.ofNat 64 i)) := by
          rw [List.filter_eq_self]
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨_, _, rfl⟩ := hx
          rfl
        rw [hfilt]
        unfold List.Nodup
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij heq
        simp only [List.length_map, List.length_range] at hi hj
        simp only [List.getElem_map, List.getElem_range] at heq
        have hv := congrArg (fun p : Bool × BitVec 64 => p.2.toNat) heq
        dsimp only at hv
        rw [store_byte_toNat hfa hi, store_byte_toNat hfa hj] at hv
        omega
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_filter, List.mem_map, List.mem_range, List.mem_flatMap] at hx hy
      obtain ⟨⟨i, hi, rfl⟩, ha⟩ := hx
      obtain ⟨⟨b, hb, j, hj, heq⟩, _⟩ := hy
      have hbw : b.1 = true := (congrArg Prod.fst heq).trans ha
      have hfa := hfit a (List.mem_cons_self ..) ha
      have hfb := hfit b (List.mem_cons_of_mem a hb) hbw
      have hle := hpw.1 b hb ha hbw
      have hv := congrArg (fun p : Bool × BitVec 64 => p.2.toNat) heq
      dsimp only at hv
      rw [store_byte_toNat hfb hj, store_byte_toNat hfa hi] at hv
      omega

theorem IncreasingStores.separated {L : List (Bool × BitVec 64 × Nat)}
    (h : IncreasingStores L) (n : Nat) (q : BitVec 64) :
    (true, q) ∈ (flatAccessBytes L).take n → (true, q) ∉ (flatAccessBytes L).drop n := by
  intro h1 h2
  have hnd := h.nodup_writes
  have hsp : flatAccessBytes L = (flatAccessBytes L).take n ++ (flatAccessBytes L).drop n :=
    (List.take_append_drop n (flatAccessBytes L)).symm
  rw [hsp, List.filter_append, List.nodup_append] at hnd
  have hm1 : (true, q) ∈ ((flatAccessBytes L).take n).filter (fun p => p.1) :=
    List.mem_filter.mpr ⟨h1, rfl⟩
  have hm2 : (true, q) ∈ ((flatAccessBytes L).drop n).filter (fun p => p.1) :=
    List.mem_filter.mpr ⟨h2, rfl⟩
  exact hnd.2.2 _ hm1 _ hm2 rfl

end IsaWitness.Cycle.Proof.L6.L3A
