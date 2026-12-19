/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Run

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- Predicate for explicit memory read/write events. -/
def isMemAccessEvent : Event → Bool
  | .memRead _ _ _ _ _ => true
  | .memWrite _ _ _ _ _ _ => true
  | _ => false

end IsaWitness.Cycle.Proof.User.Maintenance
