/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Defs

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.Translate
set_option autoImplicit false

/-- The success relation restricted to states satisfying a walk invariant. -/
def PairedSuccessOn {α : Type} (scope : State → Prop) (walk : SailM α) : Prop :=
  ∀ {s t u v : State} {a b : α} {left right : List Event}, scope s → scope t →
    WalkPair s t → walk s = .ok a u → walk t = .ok b v →
    AppendsEvents s u left → AppendsEvents t v right → ReadsAgree s t left →
    a = b ∧ left.map eraseValue = right.map eraseValue ∧ WalkPairAfter s t u v

def ScopedChecked {α : Type} (scope : State → Prop) (action : SailM α) : Prop :=
  (∀ {s t : State} {v : α}, scope s → action s = .ok v t → ∃ events, AppendsEvents s t events) ∧
    PairedSuccessOn scope action

def KeepsScope {α : Type} (scope : State → Prop) (m : SailM α) : Prop :=
  ∀ {s t : State} {a : α}, scope s → m s = .ok a t → scope t

abbrev ScopedE {ε α : Type} (scope : State → Prop) (m : SailME ε α) :=
  ScopedChecked scope (ExceptT.run m) ∧ KeepsScope scope (ExceptT.run m)

end
