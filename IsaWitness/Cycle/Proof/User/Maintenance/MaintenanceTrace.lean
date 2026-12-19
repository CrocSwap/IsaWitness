/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Run

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- Predicate identifying cache/TLB maintenance events in the event log. -/
def isMaintEvent : Event → Bool
  | .tlbi _ => true
  | .cacheOp _ => true
  | _ => false

/-- Extract the post-state of an `EStateM.Result`. -/
def resultStateM {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ s => s
  | .error _ s => s

/-- Every result (ok or error) appends only non-maintenance events. -/
def MaintFreeRun {α : Type} (action : SailM α) : Prop :=
  ∀ s : State, ∃ delta : List Event,
    (resultStateM (action s)).events.toList = s.events.toList ++ delta ∧
    ∀ e ∈ delta, isMaintEvent e = false

end IsaWitness.Cycle.Proof.User.Maintenance
