/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open ArmFull

/-- A successful false ends the group. A true passes the post-state on.
The monadic bind propagates every exception. -/
def chain (last : SailM Unit) : List (SailM Bool) → SailM Unit
  | [] => last
  | test :: rest => do
    let more ← test
    if more then chain last rest else pure ()

end
end IsaWitness.Std.Cycle.RegistryV2.Model
