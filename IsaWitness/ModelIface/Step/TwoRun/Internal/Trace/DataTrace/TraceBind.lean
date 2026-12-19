/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.EventsPrefix

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem bind_ok_elim {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

theorem pure_ok_elim {α : Type} {a v : α} {s t : State}
    (h : (Pure.pure a : SailM α) s = .ok v t) : v = a ∧ t = s := by
  simp only [Pure.pure, EStateM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem assert_ok_elim {s t : State} {u : Unit} (c : Bool) (msg : String)
    (h : ArmFull.assert c msg s = .ok u t) : c = true ∧ t = s := by
  unfold ArmFull.assert at h
  cases c with
  | false => cases h
  | true => cases h; exact ⟨rfl, rfl⟩

end IsaWitness.Std.Leak
