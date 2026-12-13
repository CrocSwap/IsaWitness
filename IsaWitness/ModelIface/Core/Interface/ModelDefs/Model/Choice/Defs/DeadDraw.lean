/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Model.Choice.Defs.DeadDraw` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- The non-oracle part of a state: registers, memory, tags, cycle count, output and events. -/
abbrev Obs := Regs × Std.ExtHashMap Nat (BitVec 8) × Unit × Nat × Array String × Array Event

/-- Everything in `s` except the oracle (`choiceState`, `choiceOcc`). -/
def obs (s : State) : Obs := (s.regs, s.mem, s.tags, s.cycleCount, s.sailOutput, s.events)

/-- `s` and `s'` differ at most in the oracle. -/
def OracleVariant (s s' : State) : Prop := obs s = obs s'

/-- The oracle draws of `m` never reach `out`: from oracle variants, both runs fail, or both succeed
with equal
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
def OracleOnly {α : Type} (m : SailM α) : Prop := ∀ s : State, ∃ v u, m s = .ok v u ∧ OracleVariant
    s u

end IsaWitness.Std
