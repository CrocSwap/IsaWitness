/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.FirstFault

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

variable {α : Type} {call : Nat → SailM α} {i : Nat} {is : List Nat} {s u t : State}
  {e : Sail.Error exception}

public theorem completed_cons :
    Completed call (i :: is) s t ↔ ∃ v u, call i s = .ok v u ∧ Completed call is u t := by
  constructor
  · intro h; cases h with | cons h hs => exact ⟨_, _, h, hs⟩
  · rintro ⟨_, _, h, hs⟩; exact .cons h hs

/-- Transport any state projection through the completed prefix. In
particular the projection can be memory, with a lane-specific store update. -/
public theorem Completed.fold {β : Type} (project : State → β) (update : β → Nat → β)
    (step : ∀ i ∈ is, ∀ s v u, call i s = .ok v u → project u = update (project s) i)
    (h : Completed call is s t) : project t = is.foldl update (project s) := by
  induction h with
  | nil => rfl
  | @cons i tail s v u t ok _ ih =>
    rw [List.foldl_cons, ← step i (by simp) s v u ok]
    exact ih (fun j hj => step j (List.mem_cons_of_mem _ hj))

public theorem firstFault_nil : ¬ FirstFault call [] s e t := by
  rintro ⟨done, i, rest, u, eq, _⟩
  cases done <;> cases eq

public theorem firstFault_cons :
    FirstFault call (i :: is) s e t ↔ call i s = .error e t ∨
      ∃ v u, call i s = .ok v u ∧ FirstFault call is u e t := by
  constructor
  · rintro ⟨done, j, rest, w, eq, prefixOk, fail⟩
    cases done with
    | nil =>
      cases eq
      cases prefixOk
      exact .inl fail
    | cons a tail =>
      cases eq
      obtain ⟨v, u, ok, more⟩ := completed_cons.mp prefixOk
      exact .inr ⟨v, u, ok, tail, j, rest, w, rfl, more, fail⟩
  · rintro (fail | ⟨v, u, ok, done, j, rest, w, eq, more, fail⟩)
    · exact ⟨[], i, is, s, rfl, .nil s, fail⟩
    · exact ⟨i :: done, j, rest, w, by rw [eq]; rfl, .cons ok more, fail⟩

end IsaWitness.Std.Forms.Sve.Bytes
