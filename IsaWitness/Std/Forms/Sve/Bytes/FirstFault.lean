/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Completed

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

/-- For an ordered list of active lanes, exactly the prefix through the
failing lane is attempted. The failed call supplies the final state directly,
including any walk or exception effects. This is independent of which events
are visible to an observer. -/
@[expose] public def FirstFault {α : Type} (call : Nat → SailM α) (active : List Nat)
    (s : State) (e : Sail.Error exception) (t : State) : Prop :=
  ∃ done i rest u, active = done ++ i :: rest ∧
    Completed call done s u ∧ call i u = .error e t

end IsaWitness.Std.Forms.Sve.Bytes
