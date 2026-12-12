/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Program
public import IsaWitness.Std.Cycle.RegistryV2.Ready

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable {model : String} {k : Key model}

/-- Exact Sail result, including non-normal exits. Laws may only be required
in the lawful branch, whose FP restriction is recorded in Region. -/
def Step {d : Descriptor k} (p : Program d) : Prop :=
  if p.lawful then
    ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : p.Fields) (pc : Int) (s : State),
      Ready d s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (p.encode x) : SailM Unit) s = (c.prog real x).run s
  else
    ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields) (pc : Int) (s : State),
      Ready d s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (p.encode x) : SailM Unit) s = (c.prog real x).run s

end
end IsaWitness.Std.RegistryV2
