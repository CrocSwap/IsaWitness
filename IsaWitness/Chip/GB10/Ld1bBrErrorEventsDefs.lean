/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false

/-- Failed loads contribute only completed one-byte reads. -/
@[expose] public def ErrorEvents (vl : Nat) (s z : State) : Prop :=
  let tr := dataVATraceV3 (eventDelta s z)
  EventsPrefix s z ∧ tr.length ≤ Sail.Int.toNatChecked (Int.ediv vl 8) ∧
    ∀ row ∈ tr, ∃ va, row = (some va,1,false)

end IsaWitness.Chip.GB10.Ld1bBrRegistry
