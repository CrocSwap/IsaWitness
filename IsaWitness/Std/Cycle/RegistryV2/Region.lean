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

/-- Bidirectional encoding and reachable cases for the exact descriptor. -/
structure Region {d : Descriptor k} (p : Program d) : Prop where
  mask : ∀ x, p.encode x &&& d.mask = d.value
  injective : Function.Injective p.encode
  onto : ∀ w, w &&& d.mask = d.value → (∀ c ∈ d.reserved, w &&& c.1 ≠ c.2) →
    ∃ x, p.encode x = w
  sat : ∀ c ∈ p.cases, ∃ s : State, Ready d s ∧ c.ctx.Holds s.regs
  covers : ∀ s : State, Ready d s → ∃ c ∈ p.cases, c.ctx.Holds s.regs
  lawfulFP : p.lawful = true → d.isFP = true

end
end IsaWitness.Std.RegistryV2
