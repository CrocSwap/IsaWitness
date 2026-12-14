/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.B

public section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

variable {pass fault : Nat → State → State → Prop} {s t : State}
  {xs done : List Nat} {pending : Option Nat}

theorem ByteFold.beforeFault (run : ByteFold pass fault xs s t done pending) :
    ∃ u, ByteFold pass (fun _ _ _ => False) done s u done none ∧
      match pending with
      | none => t = u
      | some i => fault i u t := by
  induction run with
  | done => exact ⟨_, .done _, rfl⟩
  | stop h => exact ⟨_, .done _, h⟩
  | @next _ _ _ _ _ _ lastId h _ ih =>
    obtain ⟨u, pre, last⟩ := ih
    cases lastId <;> exact ⟨u, .next h pre, last⟩

theorem ByteFold.mapCalls {pass' fault' : Nat → State → State → Prop}
    (run : ByteFold pass fault xs s t done pending)
    (ok : ∀ i ∈ xs, ∀ x y, pass i x y → pass' i x y)
    (bad : ∀ i ∈ xs, ∀ x y, fault i x y → fault' i x y) :
    ByteFold pass' fault' xs s t done pending := by
  induction run with
  | done => exact .done _
  | stop h => exact .stop (bad _ List.mem_cons_self _ _ h)
  | next h _ ih =>
    exact .next (ok _ List.mem_cons_self _ _ h)
      (ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
        (fun i hi => bad i (List.mem_cons_of_mem _ hi)))

end IsaWitness.Std.SveV1
