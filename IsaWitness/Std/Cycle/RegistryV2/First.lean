/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Clause

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Reference search within a segment. The second segment is consulted only
if the first found no active guard. The model correspondence is a separate proof. -/
def firstActive {X K : Type} (x : X) (floor : Int) :
    List (Clause X K) → Option K
  | [] => none
  | c :: cs => if floor < c.see ∧ c.guard x = true then some c.key else firstActive x floor cs

end
end IsaWitness.Std.RegistryV2
