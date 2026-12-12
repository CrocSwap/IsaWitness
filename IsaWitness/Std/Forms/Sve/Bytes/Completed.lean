/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Schema.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

/-- The exact states of a sequence of completed calls, in lane order.
Addresses may alias and the state for each lane includes all earlier effects. -/
public inductive Completed {α : Type} (call : Nat → SailM α) : List Nat → State → State → Prop where
  | nil (s) : Completed call [] s s
  | cons {i is s v u t} : call i s = .ok v u → Completed call is u t → Completed call (i :: is) s t

end IsaWitness.Std.Forms.Sve.Bytes
