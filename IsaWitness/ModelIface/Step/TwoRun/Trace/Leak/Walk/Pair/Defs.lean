/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.Translate
set_option autoImplicit false

/-- Agreement on the pre-translation public registers and oracle. -/
structure WalkPair (s t : State) : Prop where
  regs : UserContentRegsEq s.regs t.regs
  oracle : s.choiceState = t.choiceState
  occurrences : s.choiceOcc = t.choiceOcc

def ReadsAgree (s t : State) (events : List Event) : Prop :=
  ∀ pa ∈ events.flatMap readBytes, memOf s pa = memOf t pa

def PreservesMemoryAgreement (s t u v : State) : Prop :=
  ∀ pa, memOf s pa = memOf t pa → memOf u pa = memOf v pa

def AppendsEvents (s t : State) (events : List Event) : Prop :=
  t.events.toList = s.events.toList ++ events

structure WalkPairAfter (s t u v : State) : Prop where
  pair : WalkPair u v
  memory : PreservesMemoryAgreement s t u v

def PairedSuccess {α : Type} (walk : SailM α) : Prop :=
  ∀ {s t u v : State} {a b : α} {left right : List Event},
    WalkPair s t → walk s = .ok a u → walk t = .ok b v →
    AppendsEvents s u left → AppendsEvents t v right → ReadsAgree s t left →
    a = b ∧ left.map eraseValue = right.map eraseValue ∧ WalkPairAfter s t u v

/-- Append-only execution gives the compositional event witnesses. -/
def SuccessAppends {α : Type} (walk : SailM α) : Prop :=
  ∀ {s t : State} {v : α}, walk s = .ok v t → ∃ events, AppendsEvents s t events

def afterOcc (site : Nat) (s : State) : State :=
  { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }

def Checked {α : Type} (action : SailM α) :=
  SuccessAppends action ∧ PairedSuccess action

abbrev CheckedE {ε α : Type} (action : SailME ε α) :=
  Checked (ExceptT.run action)

end
