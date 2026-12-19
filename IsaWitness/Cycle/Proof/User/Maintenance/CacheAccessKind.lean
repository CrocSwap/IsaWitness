/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.MemCall

@[expose] public section
open Sail ArmFull
namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- A cache-maintenance access descriptor has `acctype ∈ {.AccessType_DC, .AccessType_IC}`. -/
def isCacheMaintAccType (k : AccessType) : Bool :=
  match k with
  | .AccessType_DC => true
  | .AccessType_IC => true
  | _ => false

end IsaWitness.Cycle.Proof.User.Maintenance
