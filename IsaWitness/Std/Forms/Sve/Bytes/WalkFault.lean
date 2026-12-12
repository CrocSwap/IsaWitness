/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Prefix
public import IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Walk

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

private theorem error_bind {α : Type} (m : SailM α) (k : α → SailM Unit)
    (s : State) (e : Sail.Error exception) (t : State) :
    (m >>= k) s = .error e t ↔
      m s = .error e t ∨ ∃ v u, m s = .ok v u ∧ k v u = .error e t := by
  cases h : m s <;> simp [bind, EStateM.bind, h, and_assoc]

/-- A predicated walk can fail only at an active lane. The private accumulator
is never committed on failure. The converse permits replay from a known prefix. -/
public theorem walk_fault {α β : Type} (enabled : Nat → Bool) (call : Nat → SailM α)
    (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog)
    (advance : Nat → β → α → β) (skip : Nat → β → β)
    (finishOk : ∀ b s e t, (finish b).run s ≠ .error e t)
    (next : ∀ i b k s, (step i b k).run s =
      if enabled i then (call i >>= fun v => (k (advance i b v)).run) s else (k (skip i b)).run s)
    (n i : Nat) (b : β) (s : State) (e : Sail.Error exception) (t : State) :
    (walk step finish n i b).run s = .error e t ↔
      FirstFault call ((List.range' i n).filter enabled) s e t := by
  induction n generalizing i b s with
  | zero =>
    simp only [walk, List.range', List.filter_nil]
    exact iff_of_false (finishOk b s e t) firstFault_nil
  | succ n ih =>
    rw [walk, next, List.range', List.filter_cons]
    cases h : enabled i
    · simp only [Bool.false_eq_true, ite_false]
      exact ih ..
    · simp only [ite_true, error_bind, firstFault_cons, ih]

end IsaWitness.Std.Forms.Sve.Bytes
