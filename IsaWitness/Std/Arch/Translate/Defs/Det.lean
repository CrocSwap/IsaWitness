module
public import IsaWitness.Std.Arch.Translate.Defs.Run
public import Lean

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Det` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Det`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

-- CORE: two-run (relational) execution judgement. Oracle draws are keyed by (site, occurrence counter), so two runs
-- of a query from states with equal registers can draw different values; `DetH` relates the two results and lets one
-- tactic (`det_tac`) step both runs in lockstep, closing on equality of the fields the query assigns.

/-- Runs of `m` from `t` and of `m'` from `t'` (both with `s0`'s registers) either both succeed, changing only the
oracle occurrence counters and returning values related by `R`, or both fail. -/
def DetH {α : Type} (m m' : SailM α) (s0 : State) (R : α → α → Prop) : Prop :=
  ∀ t t' : State, t.regs = s0.regs → t'.regs = s0.regs →
    (∃ v u v' u', m t = .ok v u ∧ m' t' = .ok v' u' ∧ Frame t u ∧ Frame t' u' ∧ R v v') ∨
    (∃ e u e' u', m t = .error e u ∧ m' t' = .error e' u')

/-- From any state with `s0`'s registers, `x` succeeds with the value `v` (fixed: a function of `s0`'s registers),
changing only the oracle occurrence counters. Lets a branch that only reads registers be joined into one term. -/
def EvalTo {α : Type} (x : SailM α) (s0 : State) (v : α) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ u, x t = .ok v u ∧ Frame t u

end IsaWitness.Std.Translate.Proof
