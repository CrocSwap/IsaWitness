/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.Det` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
/-- Runs of `m` from `t` and of `m'` from `t'` (both with `s0`'s registers) either both succeed,
changing only the
oracle occurrence counters and returning values related by `R`, or both fail. -/
def DetH {α : Type} (m m' : SailM α) (s0 : State) (R : α → α → Prop) : Prop :=
  ∀ t t' : State, t.regs = s0.regs → t'.regs = s0.regs →
    (∃ v u v' u', m t = .ok v u ∧ m' t' = .ok v' u' ∧ Frame t u ∧ Frame t' u' ∧ R v v') ∨
    (∃ e u e' u', m t = .error e u ∧ m' t' = .error e' u')

/-- From any state with `s0`'s registers, `x` succeeds with the value `v` (fixed: a function of
`s0`'s registers),
changing only the oracle occurrence counters. Lets a branch that only reads registers be joined into
one term. -/
def EvalTo {α : Type} (x : SailM α) (s0 : State) (v : α) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ u, x t = .ok v u ∧ Frame t u

end IsaWitness.Std.Translate.Proof
