/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Std.Base.Features

@[expose] public section

/-!
# Dead draws

The model resolves UNKNOWN values, IMPLEMENTATION DEFINED choices and CONSTRAINED UNPREDICTABLE picks by drawing from
an oracle: the state's `choiceState`, addressed by per-site occurrence counters `choiceOcc`. A draw is *dead* for an
output when no oracle can change that output.

* `obs s` is everything in a state except the oracle.
* `OracleVariant s s'`: the two states differ at most in the oracle.
* `DeadDraw m out`: from any two oracle variants, `m` either fails on both or succeeds on both with equal `out`.
  `out` sees the result value and the final state; `DeadDraw.val` is the value-only form and `DeadDraw.obs` the
  form that also fixes the final non-oracle state.

Composition: `DeadDraw.bind` threads a result and non-oracle state that are oracle-independent;
`DeadDraw.bind_oracleOnly` drops a step that touches only the oracle (a draw whose value is unused). A query whose
result is fixed by the registers is dead for its value (`DeadDraw.regsOnly`). Proofs about whole model functions use
the lockstep two-run judgement of the Kit, which implies `DeadDraw` for the fields it relates.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false

/-- The non-oracle part of a state: registers, memory, tags, cycle count, output and events. -/
abbrev Obs := Regs × Std.ExtHashMap Nat (BitVec 8) × Unit × Nat × Array String × Array Event

/-- Everything in `s` except the oracle (`choiceState`, `choiceOcc`). -/
def obs (s : State) : Obs := (s.regs, s.mem, s.tags, s.cycleCount, s.sailOutput, s.events)

/-- `s` and `s'` differ at most in the oracle. -/
def OracleVariant (s s' : State) : Prop := obs s = obs s'

/-- The oracle draws of `m` never reach `out`: from oracle variants, both runs fail, or both succeed with equal
`out` of value and final state. -/
def DeadDraw {α β : Type} (m : SailM α) (out : α → State → β) : Prop :=
  ∀ s s' : State, OracleVariant s s' →
    (∃ v u v' u', m s = .ok v u ∧ m s' = .ok v' u' ∧ out v u = out v' u') ∨
    (∃ e u e' u', m s = .error e u ∧ m s' = .error e' u')

/-- Value-only form. -/
abbrev DeadDraw.Val {α β : Type} (m : SailM α) (out : α → β) : Prop := DeadDraw m fun v _ => out v

/-- Value and non-oracle final state. -/
abbrev DeadDraw.Obs {α : Type} (m : SailM α) : Prop := DeadDraw m fun v u => (v, obs u)

/-- `m` changes only the oracle and always succeeds (a draw, an occurrence-label step). -/
def OracleOnly {α : Type} (m : SailM α) : Prop := ∀ s : State, ∃ v u, m s = .ok v u ∧ OracleVariant s u

end IsaWitness.Std

