/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull

/-- A source site specialized to the word and model arguments. Its body
includes operand extraction and any local exceptions after the SEE write. -/
structure Site (α : Type) where
  pattern : Bool
  rank : Int
  body : SailM α

end
end IsaWitness.Std.Cycle.RegistryV2.Model
