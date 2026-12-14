/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.MappedStore

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

/-- NewAccDesc retains the Boolean toplevel field from child 27 of occurrence 769. -/
def withTop (b : Bool) : State :=
  let o : Oracle := fun l p => match p with
    | .bool => match l with
      | .child (.occ 769 _) 27 => b
      | _ => start.choiceState.1 l .bool
    | p => start.choiceState.1 l p
  { start with choiceState := (o, start.choiceState.2) }

theorem top_draw :
    (ifetchAcc (withTop false)).map AccessDescriptor.toplevel = some false ∧
    (ifetchAcc (withTop true)).map AccessDescriptor.toplevel = some true := by
  decide +kernel

theorem counterexample :
    ∃ s t : State, t.regs = s.regs ∧ t.mem = s.mem ∧ t.choiceOcc = s.choiceOcc ∧
      t.choiceState ≠ s.choiceState ∧ ifetchAcc t ≠ ifetchAcc s ∧
      (ifetchAcc t).map (fun a => accessOf a true) =
        (ifetchAcc s).map (fun a => accessOf a true) := by
  refine ⟨withTop false, withTop true, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro eq
    have bad := congrArg (fun o : Oracle × Nat => o.1 (.child (.occ 769 0) 27) .bool) eq
    exact Bool.noConfusion (show true = false from bad)
  · intro eq
    have bad := top_draw.2
    rw [eq, top_draw.1] at bad
    contradiction
  · rfl

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
