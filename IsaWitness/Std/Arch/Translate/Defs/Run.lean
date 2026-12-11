module
public import IsaWitness.Std.Arch.Translate.Defs.Draws

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.Run` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.Run`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- Two states agree on everything except the oracle occurrence counters. -/
def Frame (s t : State) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.choiceState = s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags

/-- `m` run from `s` succeeds with a value and final state satisfying `P`. -/
def Runs {α : Type} (m : SailM α) (s : State) (P : α → State → Prop) : Prop :=
  ∃ v t, m s = .ok v t ∧ P v t

/-- A query that reads only registers: from any state with `s`'s registers it returns `v` and changes nothing. -/
def RegsVal {α : Type} (m : SailM α) (s : State) (v : α) : Prop := ∀ t : State, t.regs = s.regs → m t = .ok v t

/-- A computation that always succeeds and changes nothing but the oracle occurrence counters. -/
def FrameOk {α : Type} (m : SailM α) : Prop := ∀ t : State, ∃ v t', m t = .ok v t' ∧ Frame t t'

/-- From any state with `s0`'s registers, `m` succeeds, changes only the oracle occurrence counters, and its result
satisfies `Q` (a property of the fields the function assigns: oracle draws make the rest depend on the counters). -/
def RegsRuns {α : Type} (m : SailM α) (s0 : State) (Q : α → Prop) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ v t', m t = .ok v t' ∧ Frame t t' ∧ Q v

/-- From any state with `s0`'s registers, `m` succeeds and changes only the oracle occurrence counters. -/
def RegsFrameOk {α : Type} (m : SailM α) (s0 : State) : Prop :=
  ∀ t : State, t.regs = s0.regs → ∃ v t', m t = .ok v t' ∧ Frame t t'

/-- `t` is `s` with the events `evs` appended (and possibly other oracle occurrence counters). -/
def FrameEv (s t : State) (evs : List Event) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.events.toList = s.events.toList ++ evs ∧ t.choiceState = s.choiceState ∧
    t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags

/-- `m` run from `s` either returns normally with `Pok` or throws an early-return value with `Pth`; it never raises a
model error. -/
def RunsE {ε α : Type} (m : SailME ε α) (s : State) (Pok : α → State → Prop) (Pth : ε → State → Prop) : Prop :=
  ∃ (r : Except (Sail.Error exception ⊕ ε) α) (t : State), ExceptT.run m s = EStateM.Result.ok r t ∧
    match r with
    | .ok a => Pok a t
    | .error (.inr e) => Pth e t
    | .error (.inl _) => False

end IsaWitness.Std.Translate.Proof
