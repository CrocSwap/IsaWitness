/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Run
public import IsaWitness.Std.Base.Draw

@[expose] public section

/-! # Outcomes: no model-internal error on safe paths

`Prog.noModelError_of_safe`: when every draw on a program is `Safe` and every call on it ends without a
model-internal error, every run of the program ends normally or in an architectural exception. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false

private theorem of_isSome_error {α β : Type} (e : Sail.Error ArmFull.exception) (s s' : State)
    (h : (Outcome.of (EStateM.Result.error e s : EStateM.Result _ State α)).isSome) :
    (Outcome.of (EStateM.Result.error e s' : EStateM.Result _ State β)).isSome := by
  cases e <;> simp_all [Outcome.of]

theorem Prog.noModelError_of_safe {p : Prog} (h : p.Safe) : p.NoModelError := by
  induction h with
  | done => intro s; simp [Outcome.of]
  | setRegs _ ih => intro s; simpa using ih _
  | bump _ ih => intro s; simpa using ih _
  | skip _ ih => intro s; simpa using ih _
  | peek _ ih => intro s; simpa using ih _ _
  | choose hu _ ih =>
    intro s
    obtain ⟨v, hv⟩ := undef_pure _ hu (nextLabel _ s) (bumpState _ s)
    simp only [Prog.run_choose]
    split
    · rename_i v' s' heq
      exact ih v' s'
    · rename_i e s' heq
      rw [hv] at heq
      cases heq
  | test _ _ iht ihe =>
    intro s
    simp only [Prog.run_test]
    split
    · exact iht s
    · exact ihe s
  | call hc _ ih =>
    rename_i c _
    intro s
    simp only [Prog.run_call]
    have hcs := hc s
    split
    · exact ih _ _
    · rename_i e s' heq
      rw [heq] at hcs
      exact of_isSome_error e s' s' hcs
  | raise => intro s; simp [Outcome.of]

end IsaWitness.Std
