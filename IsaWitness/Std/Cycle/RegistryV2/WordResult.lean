/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Entry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- One reconstructing field tuple, a covered case and exact Sail result at
the same state and word. The case and fields are independent of the carrier. -/
def WordResult {model : String} {k : Key model} (e : Entry k)
    (w : BitVec 32) (s : State) : Prop :=
  ∃ x, e.program.encode x = w ∧ (∀ y, e.program.encode y = w → y = x) ∧
    ∃ c ∈ e.program.cases, c.ctx.Holds s.regs ∧
      ∀ (real : Type) [SailReal real], (e.program.lawful = true → SailReal.Laws real) →
      ∀ pc : Int, (__DecodeA64 (real := real) pc w : SailM Unit) s = (c.prog real x).run s

end
end IsaWitness.Std.RegistryV2
