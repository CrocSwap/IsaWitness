/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.First

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {X K : Type} {x : X} {floor : Int} {k : K}

theorem first_append (a b : List (Clause X K)) :
    firstActive x floor (a ++ b) =
      match firstActive x floor a with
      | some j => some j
      | none => firstActive x floor b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : floor < c.see ∧ c.guard x = true
    · simp only [List.cons_append, firstActive, ite_eq_left h]
    · simp only [List.cons_append, firstActive, ite_eq_right h, ih]

theorem first_none (cs : List (Clause X K)) :
    firstActive x floor cs = none ↔
      ∀ c ∈ cs, ¬ (floor < c.see ∧ c.guard x = true) := by
  induction cs with
  | nil => simp [firstActive]
  | cons c cs ih =>
    by_cases h : floor < c.see ∧ c.guard x = true
    · rw [firstActive, ite_eq_left h, List.forall_mem_cons]
      constructor
      · intro e; cases e
      · intro e; exact False.elim (e.1 h)
    · rw [firstActive, ite_eq_right h, ih, List.forall_mem_cons]
      exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩

/-- Membership alone does not justify selection. Every earlier guard is inactive. -/
theorem first_hit (cs : List (Clause X K)) :
    firstActive x floor cs = some k ↔
      ∃ before c after, cs = before ++ c :: after ∧
        (∀ b ∈ before, ¬ (floor < b.see ∧ b.guard x = true)) ∧
        floor < c.see ∧ c.guard x = true ∧ c.key = k := by
  constructor
  · induction cs with
    | nil => intro h; cases h
    | cons c cs ih =>
      intro h
      rw [firstActive] at h
      by_cases hc : floor < c.see ∧ c.guard x = true
      · rw [ite_eq_left hc] at h
        exact ⟨[], c, cs, rfl, by simp, hc.1, hc.2, Option.some.inj h⟩
      · rw [ite_eq_right hc] at h
        obtain ⟨pre, a, post, rfl, hp, ha⟩ := ih h
        exact ⟨c :: pre, a, post, rfl, List.forall_mem_cons.mpr ⟨hc, hp⟩, ha⟩
  · rintro ⟨pre, c, post, rfl, hp, hs, hg, rfl⟩
    rw [first_append, (first_none pre).mpr hp]
    change firstActive x floor (c :: post) = _
    rw [firstActive, ite_eq_left ⟨hs, hg⟩]

end
end IsaWitness.Std.RegistryV2
