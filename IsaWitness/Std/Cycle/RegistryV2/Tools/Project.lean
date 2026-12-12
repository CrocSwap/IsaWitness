/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.First

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {A X K : Type}

/-- Move the projection of the selected source clause through ordered search. -/
theorem project_search (rows : List A) (key : A → K) (rank : A → Int)
    (test : A → X → Bool) (x : X) (floor : Int) :
    firstActive x floor (rows.map (fun a => ⟨key a, rank a, test a⟩)) =
      (rows.find? (fun a => decide (floor < rank a) && test a x)).map key := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    by_cases h : floor < rank a
    · cases hg : test a x <;> simp [firstActive, List.find?, h, hg, ih]
    · simp [firstActive, List.find?, h, ih]

theorem project_initial (rows : List A) (key : A → K)
    (test : A → X → Bool) (x : X) :
    firstActive x (-1) (rows.map (fun a => ⟨key a, 0, test a⟩)) =
      (rows.find? (fun a => test a x)).map key := by
  rw [project_search rows key (fun _ => 0) test x (-1)]
  rfl

end
end IsaWitness.Std.RegistryV2
