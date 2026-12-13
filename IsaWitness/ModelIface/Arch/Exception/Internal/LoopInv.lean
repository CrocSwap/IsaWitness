/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Loop invariants: a state invariant preserved by every successful body step of an `IntRange`
  loop. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- A state invariant preserved by every successful body step is preserved by a successful
  `IntRange` loop. -/
theorem intRange_loop_inv {β : Type} (P : State → Prop) (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i m v s r t, P s → body i m v s = .ok r t → P t)
    (value : β) (index : Int) (aligned : (index - range.start) % range.step = 0) :
    ∀ s r t, P s → IntRange.forIn'.loop range body value index aligned s = .ok r t → P t := by
  induction value, index, aligned using IntRange.forIn'.loop.induct range with
  | case1 value index aligned member ih =>
    intro s r t hs h
    rw [IntRange.forIn'.loop.eq_1] at h
    simp only [dite_eq_left member] at h
    cases hbo : body index member value s with
    | error e u => simp [bind, EStateM.bind, hbo] at h
    | ok step u =>
      have hu := hb index member value s step u hs hbo
      cases step with
      | done v =>
        simp [bind, EStateM.bind, hbo, pure, EStateM.pure] at h
        rw [← h.2]; exact hu
      | yield v =>
        simp only [bind, EStateM.bind, hbo] at h
        exact ih v u r t hu h
  | case2 value index aligned outside =>
    intro s r t hs h
    rw [IntRange.forIn'.loop.eq_1] at h
    simp [dite_eq_right outside, pure, EStateM.pure] at h
    rw [← h.2]; exact hs

theorem intRange_forIn_inv {β : Type} (P : State → Prop) (range : IntRange) (init : β)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i m v s r t, P s → body i m v s = .ok r t → P t) (s : State) (r : β) (t : State)
    (hs : P s) (h : IntRange.forIn' range init body s = .ok r t) : P t := by
  unfold IntRange.forIn' at h
  exact intRange_loop_inv P range body hb _ _ _ s r t hs h

end IsaWitness.Std.Exception
