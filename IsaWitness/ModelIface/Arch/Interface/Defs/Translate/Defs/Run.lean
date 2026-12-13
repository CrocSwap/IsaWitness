/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.Run` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
/-- Two states agree on everything except the oracle occurrence counters. -/
def Frame (s t : State) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.choiceState = s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags

/-- A computation that always succeeds and changes nothing but the oracle occurrence counters. -/
def FrameOk {α : Type} (m : SailM α) : Prop := ∀ t : State, ∃ v t', m t = .ok v t' ∧ Frame t t'

/-- From any state with `s0`'s registers, `m` succeeds, changes only the oracle occurrence counters,
and its result
satisfies `Q` (a property of the fields the function assigns: oracle draws make the rest depend on
the counters). -/
def RegsRuns {α : Type} (m : SailM α) (s0 : State) (Q : α → Prop) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ v t', m t = .ok v t' ∧ Frame t t' ∧ Q v

/-- From any state with `s0`'s registers, `m` succeeds and changes only the oracle occurrence
  counters. -/
def RegsFrameOk {α : Type} (m : SailM α) (s0 : State) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ v t', m t = .ok v t' ∧ Frame t t'

/-- `t` is `s` with the events `evs` appended (and possibly other oracle occurrence counters). -/
def FrameEv (s t : State) (evs : List Event) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.events.toList = s.events.toList ++ evs ∧ t.choiceState =
      s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags

/-- `m` run from `s` either returns normally with `Pok` or throws an early-return value with `Pth`;
it never raises a
model error. -/
def RunsE {ε α : Type} (m : SailME ε α) (s : State) (Pok : α → State → Prop) (Pth : ε → State →
    Prop) : Prop :=
  ∃ (r : Except (Sail.Error exception ⊕ ε) α) (t : State), ExceptT.run m s = EStateM.Result.ok r t ∧
    match r with
    | .ok a => Pok a t
    | .error (.inr e) => Pth e t
    | .error (.inl _) => False

/-- `m` run from `s` succeeds with a value and final state satisfying `P`. -/
def Runs {α : Type} (m : SailM α) (s : State) (P : α → State → Prop) : Prop :=
  ∃ v t, m s = .ok v t ∧ P v t

end IsaWitness.Std.Translate.Proof
