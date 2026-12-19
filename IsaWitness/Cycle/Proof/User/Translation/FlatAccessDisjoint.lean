/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatAccessDefs

@[expose] public section

/-! # User Lane L3A (M5): `FlatAccessDisjoint` — no read of a written byte in flat access lists -/

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem flatAccessBytes_append (L1 L2 : List (Bool × BitVec 64 × Nat)) :
    flatAccessBytes (L1 ++ L2) = flatAccessBytes L1 ++ flatAccessBytes L2 := by
  simp [flatAccessBytes]

theorem flatAccessBytes_kind {L : List (Bool × BitVec 64 × Nat)} {w : Bool} {q : BitVec 64}
    (h : (w, q) ∈ flatAccessBytes L) : ∃ a ∈ L, a.1 = w := by
  simp only [flatAccessBytes, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, _, _, e⟩ := h
  exact ⟨a, ha, congrArg Prod.fst e⟩

theorem flatAccessBytes_store_noRead {L : List (Bool × BitVec 64 × Nat)}
    (h : ∀ a ∈ L, a.1 = true) (q : BitVec 64) : (false, q) ∉ flatAccessBytes L := by
  intro hm
  obtain ⟨a, ha, e⟩ := flatAccessBytes_kind hm
  rw [h a ha] at e; cases e

theorem flatAccessBytes_load_noWrite {L : List (Bool × BitVec 64 × Nat)}
    (h : ∀ a ∈ L, a.1 = false) (q : BitVec 64) : (true, q) ∉ flatAccessBytes L := by
  intro hm
  obtain ⟨a, ha, e⟩ := flatAccessBytes_kind hm
  rw [h a ha] at e; cases e

theorem noReadOfWrite_store {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = true) :
    ∀ q, (true, q) ∈ flatAccessBytes L → (false, q) ∉ flatAccessBytes L :=
  fun q _ => flatAccessBytes_store_noRead h q

theorem noReadOfWrite_load {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = false) :
    ∀ q, (true, q) ∈ flatAccessBytes L → (false, q) ∉ flatAccessBytes L :=
  fun q hw => absurd hw (flatAccessBytes_load_noWrite h q)

theorem noReadOfWrite_append {L1 L2 : List (Bool × BitVec 64 × Nat)}
    (h1 : ∀ q, (true, q) ∈ flatAccessBytes L1 → (false, q) ∉ flatAccessBytes L1)
    (h2 : ∀ q, (true, q) ∈ flatAccessBytes L2 → (false, q) ∉ flatAccessBytes L2)
    (h12 : ∀ q, (true, q) ∈ flatAccessBytes L1 → (false, q) ∉ flatAccessBytes L2)
    (h21 : ∀ q, (true, q) ∈ flatAccessBytes L2 → (false, q) ∉ flatAccessBytes L1) :
    ∀ q, (true, q) ∈ flatAccessBytes (L1 ++ L2) → (false, q) ∉ flatAccessBytes (L1 ++ L2) := by
  intro q hw hr
  rw [flatAccessBytes_append, List.mem_append] at hw hr
  rcases hw with hw | hw <;> rcases hr with hr | hr
  · exact h1 q hw hr
  · exact h12 q hw hr
  · exact h21 q hw hr
  · exact h2 q hw hr

theorem noReadOfWrite_store_load {S Ld : List (Bool × BitVec 64 × Nat)}
    (hs : ∀ a ∈ S, a.1 = true) (hl : ∀ a ∈ Ld, a.1 = false)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    ∀ q, (true, q) ∈ flatAccessBytes (S ++ Ld) → (false, q) ∉ flatAccessBytes (S ++ Ld) :=
  noReadOfWrite_append (noReadOfWrite_store hs) (noReadOfWrite_load hl) disj
    (fun q hw => absurd hw (flatAccessBytes_load_noWrite hl q))

theorem noReadOfWrite_load_store {Ld S : List (Bool × BitVec 64 × Nat)}
    (hl : ∀ a ∈ Ld, a.1 = false) (hs : ∀ a ∈ S, a.1 = true)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    ∀ q, (true, q) ∈ flatAccessBytes (Ld ++ S) → (false, q) ∉ flatAccessBytes (Ld ++ S) :=
  noReadOfWrite_append (noReadOfWrite_load hl) (noReadOfWrite_store hs)
    (fun q hw => absurd hw (flatAccessBytes_load_noWrite hl q)) disj

end IsaWitness.Cycle.Proof.User.Translation
