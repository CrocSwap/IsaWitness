/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutWrites

/-! # D369/A46: no read of a written byte in a flat access list

The no-read-of-written-byte condition on a flat access list `L`, stated inline:
`∀ q, (true, q) ∈ flatAccessBytes L → (false, q) ∉ flatAccessBytes L`.
- A pure store list reads nothing (`flatAccessBytes_store_noRead`).
- A pure load list writes nothing (`flatAccessBytes_load_noWrite`).
- So each satisfies the condition (`noReadOfWrite_store`, `noReadOfWrite_load`).
- The condition is closed under append of lists whose cross bytes are disjoint (`noReadOfWrite_append`), and in
  particular a store list followed or preceded by a load list on disjoint bytes satisfies it. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem flatAccessBytes_append (L1 L2 : List (Bool × BitVec 64 × Nat)) :
    flatAccessBytes (L1 ++ L2) = flatAccessBytes L1 ++ flatAccessBytes L2 := by
  simp [flatAccessBytes]

theorem flatAccessBytes_kind {L : List (Bool × BitVec 64 × Nat)} {w : Bool} {q : BitVec 64}
    (h : (w, q) ∈ flatAccessBytes L) : ∃ a ∈ L, a.1 = w := by
  simp only [flatAccessBytes, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, _, _, e⟩ := h
  exact ⟨a, ha, congrArg Prod.fst e⟩

/-- A pure store list reads no byte. -/
theorem flatAccessBytes_store_noRead {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = true)
    (q : BitVec 64) : (false, q) ∉ flatAccessBytes L := by
  intro hm
  obtain ⟨a, ha, e⟩ := flatAccessBytes_kind hm
  rw [h a ha] at e; cases e

/-- A pure load list writes no byte. -/
theorem flatAccessBytes_load_noWrite {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = false)
    (q : BitVec 64) : (true, q) ∉ flatAccessBytes L := by
  intro hm
  obtain ⟨a, ha, e⟩ := flatAccessBytes_kind hm
  rw [h a ha] at e; cases e

theorem noReadOfWrite_store {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = true) :
    ∀ q, (true, q) ∈ flatAccessBytes L → (false, q) ∉ flatAccessBytes L :=
  fun q _ => flatAccessBytes_store_noRead h q

theorem noReadOfWrite_load {L : List (Bool × BitVec 64 × Nat)} (h : ∀ a ∈ L, a.1 = false) :
    ∀ q, (true, q) ∈ flatAccessBytes L → (false, q) ∉ flatAccessBytes L :=
  fun q hw => absurd hw (flatAccessBytes_load_noWrite h q)

/-- **Append**: each part reads none of its own written bytes, and neither reads a byte the other writes. -/
theorem noReadOfWrite_append {L1 L2 : List (Bool × BitVec 64 × Nat)}
    (h1 : ∀ q, (true, q) ∈ flatAccessBytes L1 → (false, q) ∉ flatAccessBytes L1)
    (h2 : ∀ q, (true, q) ∈ flatAccessBytes L2 → (false, q) ∉ flatAccessBytes L2)
    (d12 : ∀ q, (true, q) ∈ flatAccessBytes L1 → (false, q) ∉ flatAccessBytes L2)
    (d21 : ∀ q, (true, q) ∈ flatAccessBytes L2 → (false, q) ∉ flatAccessBytes L1) :
    ∀ q, (true, q) ∈ flatAccessBytes (L1 ++ L2) → (false, q) ∉ flatAccessBytes (L1 ++ L2) := by
  intro q hw hr
  rw [flatAccessBytes_append, List.mem_append] at hw hr
  rcases hw with hw | hw <;> rcases hr with hr | hr
  · exact h1 q hw hr
  · exact d12 q hw hr
  · exact d21 q hw hr
  · exact h2 q hw hr

/-- A store list then a load list on disjoint bytes. -/
theorem noReadOfWrite_store_load {S Ld : List (Bool × BitVec 64 × Nat)} (hs : ∀ a ∈ S, a.1 = true)
    (hl : ∀ a ∈ Ld, a.1 = false)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    ∀ q, (true, q) ∈ flatAccessBytes (S ++ Ld) → (false, q) ∉ flatAccessBytes (S ++ Ld) :=
  noReadOfWrite_append (noReadOfWrite_store hs) (noReadOfWrite_load hl) disj
    (fun q hw => absurd hw (flatAccessBytes_load_noWrite hl q))

/-- A load list then a store list on disjoint bytes. -/
theorem noReadOfWrite_load_store {Ld S : List (Bool × BitVec 64 × Nat)} (hl : ∀ a ∈ Ld, a.1 = false)
    (hs : ∀ a ∈ S, a.1 = true)
    (disj : ∀ q, (true, q) ∈ flatAccessBytes S → (false, q) ∉ flatAccessBytes Ld) :
    ∀ q, (true, q) ∈ flatAccessBytes (Ld ++ S) → (false, q) ∉ flatAccessBytes (Ld ++ S) :=
  noReadOfWrite_append (noReadOfWrite_load hl) (noReadOfWrite_store hs)
    (fun q hw => absurd hw (flatAccessBytes_load_noWrite hl q)) disj

end
end IsaWitness.Std.Leak
