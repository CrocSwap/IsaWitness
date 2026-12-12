/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Schema.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Sequence the element programs in increasing order. The continuation
is reached only when all of their calls succeed. -/
def walk {β : Type} (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog) :
    Nat → Nat → β → Prog
  | 0, _, b => finish b
  | k+1, i, b => step i b (walk step finish k (i+1))

end IsaWitness.Std.Forms.Sve.Bytes
end
