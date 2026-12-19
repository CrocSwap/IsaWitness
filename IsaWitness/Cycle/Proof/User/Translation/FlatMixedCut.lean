/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatAccessDisjoint

@[expose] public section

/-! # User Lane L3A (M5): `FlatMixedCut` — mixed read-only and store-only flat access lists -/

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem IncreasingStores.append_loads {S Ld : List (Bool × BitVec 64 × Nat)}
    (hs : IncreasingStores S) (hl : ∀ a ∈ Ld, a.1 = false) : IncreasingStores (S ++ Ld) := by
  refine ⟨fun a ha hw => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · exact hs.1 a ha hw
    · rw [hl a ha] at hw; cases hw
  · refine List.pairwise_append.mpr ⟨hs.2, ?_, fun a _ b hb _ hbw => ?_⟩
    · exact List.Pairwise.imp_of_mem (fun {a _} ha _ _ hw => by rw [hl a ha] at hw; cases hw)
        (List.pairwise_of_forall (by intros; trivial) : Ld.Pairwise fun _ _ => True)
    · rw [hl b hb] at hbw; cases hbw

theorem IncreasingStores.loads_append {Ld S : List (Bool × BitVec 64 × Nat)}
    (hl : ∀ a ∈ Ld, a.1 = false) (hs : IncreasingStores S) : IncreasingStores (Ld ++ S) := by
  refine ⟨fun a ha hw => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · rw [hl a ha] at hw; cases hw
    · exact hs.1 a ha hw
  · refine List.pairwise_append.mpr ⟨?_, hs.2, fun a ha _ _ haw _ => ?_⟩
    · exact List.Pairwise.imp_of_mem (fun {a _} ha _ _ hw => by rw [hl a ha] at hw; cases hw)
        (List.pairwise_of_forall (by intros; trivial) : Ld.Pairwise fun _ _ => True)
    · rw [hl a ha] at haw; cases haw

theorem flatMixed_store_load {S Ld : List (Bool × BitVec 64 × Nat)}
    (hs : ∀ a ∈ S, a.1 = true) (hl : ∀ a ∈ Ld, a.1 = false)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    (∀ q, (true, q) ∈ flatAccessBytes (S ++ Ld) → (false, q) ∉ flatAccessBytes (S ++ Ld)) ∧
      (IncreasingStores S → ∀ n q, (true, q) ∈ (flatAccessBytes (S ++ Ld)).take n →
        (true, q) ∉ (flatAccessBytes (S ++ Ld)).drop n) :=
  ⟨noReadOfWrite_store_load hs hl disj, fun inc => (inc.append_loads hl).separated⟩

theorem flatMixed_load_store {Ld S : List (Bool × BitVec 64 × Nat)}
    (hl : ∀ a ∈ Ld, a.1 = false) (hs : ∀ a ∈ S, a.1 = true)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    (∀ q, (true, q) ∈ flatAccessBytes (Ld ++ S) → (false, q) ∉ flatAccessBytes (Ld ++ S)) ∧
      (IncreasingStores S → ∀ n q, (true, q) ∈ (flatAccessBytes (Ld ++ S)).take n →
        (true, q) ∉ (flatAccessBytes (Ld ++ S)).drop n) :=
  ⟨noReadOfWrite_load_store hl hs disj, fun inc => (inc.loads_append hl).separated⟩

end IsaWitness.Cycle.Proof.User.Translation
