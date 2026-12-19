/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Cycle.Proof.User.Effects.ErrorOrder
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.RangeTransfer.Defs

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `ErrorOrderComb` — algebraic `ErrorOrder` combinators (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem errorOrder_done : ErrorOrder .done := trivial

theorem errorOrder_raise (e : State → exception) : ErrorOrder (.raise e) := trivial

theorem errorOrder_bump (n : Nat) {k : Prog} (h : ErrorOrder k) : ErrorOrder (.bump n k) := h

theorem errorOrder_skip (f : Regs → List Nat) {k : Prog} (h : ErrorOrder k) :
    ErrorOrder (.skip f k) := h

theorem errorOrder_peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ a, ErrorOrder (k a)) : ErrorOrder (.peek f k) := h

theorem errorOrder_test {f : State → Bool} {t e : Prog}
    (ht : ErrorOrder t) (he : ErrorOrder e) : ErrorOrder (.test f t e) := ⟨ht, he⟩

theorem errorOrder_choose {α : Type} (n : Nat) (u : Undef α) {k : α → Prog}
    (h : ∀ a, ErrorOrder (k a)) : ErrorOrder (.choose n u k) := h

theorem errorOrder_setRegs_of_returns {g : State → Regs → Regs} {fp : Footprint} {k : Prog}
    (h : k.Calls [] ∧ k.Raises []) : ErrorOrder (.setRegs g fp k) :=
  Or.inr h

theorem errorOrder_setRegs_see {g : State → Regs → Regs} {k : Prog}
    (hk : ErrorOrder k) : ErrorOrder (.setRegs g [.bInt .SEE] k) :=
  Or.inl ⟨rfl, hk⟩

theorem errorOrder_call_nonterm {α : Type} {f : State → Call α} {k : α → Prog}
    (hnt : ∀ s, ¬ PartTakenTerm (f s)) (hk : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (.call f k) :=
  Or.inl ⟨hnt, hk⟩

theorem errorOrder_call_term {α : Type} {f : State → Call α} {k : α → Prog}
    (ht : ∀ s, PartTakenTerm (f s)) (hk : ∀ a, (k a).Calls [] ∧ (k a).Raises []) :
    ErrorOrder (.call f k) :=
  Or.inr ⟨ht, hk⟩

theorem errorOrder_rangeTransfer {α : Type}
    (step : Nat → α → (α → Prog) → Prog)
    (hstep : ∀ i a (k : α → Prog), (∀ b, ErrorOrder (k b)) → ErrorOrder (step i a k))
    (start n : Nat) (st : α) {k : α → Prog} (hk : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (RangeTransfer.programFrom start n step st k) := by
  induction n generalizing start st with
  | zero => exact hk st
  | succ n ih =>
    rw [RangeTransfer.programFrom]
    exact hstep start st _ (fun b => ih (start + 1) b)

end IsaWitness.Cycle.Proof.User.Faults
