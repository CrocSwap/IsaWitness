/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedStore.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

/-- NewAccDesc retains the Boolean toplevel field from child 27 of occurrence 769. -/
def withTop (b : Bool) : State :=
  let o : Oracle := fun l p => match p with
    | .bool => match l with
      | .child (.occ 769 _) 27 => b
      | _ => start.choiceState.1 l .bool
    | p => start.choiceState.1 l p
  { start with choiceState := (o, start.choiceState.2) }

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
