/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Run

@[expose] public section

/-! # L6 Lane L2 M11 (`SysCache`): `MaintenanceEvents` — `MaintFreeRun` combinators (D1149) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std

namespace IsaWitness.Cycle.Proof.L6.L2M11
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

theorem MaintFreeRun.of_events_eq {α : Type} (action : SailM α)
    (same : ∀ s, (resultStateM (action s)).events = s.events) : MaintFreeRun action := by
  intro s
  exact ⟨[], by rw [same, List.append_nil], fun _ h => by cases h⟩

theorem MaintFreeRun.pure {α : Type} (a : α) : MaintFreeRun (Pure.pure a : SailM α) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

theorem MaintFreeRun.throw {α : Type} (reason : Sail.Error exception) :
    MaintFreeRun (EStateM.throw reason : SailM α) :=
  MaintFreeRun.of_events_eq _ fun _ => rfl

theorem MaintFreeRun.bind {α β : Type} (a : SailM α) (next : α → SailM β)
    (first : MaintFreeRun a) (later : ∀ v, MaintFreeRun (next v)) :
    MaintFreeRun (a >>= next) := by
  intro s
  obtain ⟨d1, h1, hm1⟩ := first s
  change ∃ delta, (resultStateM (EStateM.bind a next s)).events.toList = s.events.toList ++ delta ∧
    ∀ e ∈ delta, isMaintEvent e = false
  unfold EStateM.bind
  cases ha : a s with
  | error e u =>
    rw [ha] at h1
    exact ⟨d1, h1, hm1⟩
  | ok v u =>
    rw [ha] at h1
    obtain ⟨d2, h2, hm2⟩ := later v u
    refine ⟨d1 ++ d2, ?_, ?_⟩
    · dsimp only [resultStateM] at h1
      rw [h2, h1, List.append_assoc]
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hm1 e h
      · exact hm2 e h

theorem MaintFreeRun.ite {α : Type} (c : Bool) (t e : SailM α)
    (ht : MaintFreeRun t) (he : MaintFreeRun e) :
    MaintFreeRun (if c then t else e) := by
  cases c
  · exact he
  · exact ht

end IsaWitness.Cycle.Proof.L6.L2M11
