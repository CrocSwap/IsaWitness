/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Program

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable {model : String} {k : Key model}

/-- Preserve each local effect bound. The view-specific invisibility theorem
belongs to the policy that uses that view. -/
structure Effects {d : Descriptor k} (p : Program d) : Prop where
  reads : ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields), (c.prog real x).Reads p.reads
  writes : ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields), (c.prog real x).Writes p.writes
  calls : ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields), (c.prog real x).Calls p.calls
  choices : ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields),
    (c.prog real x).ChoiceSites p.choices
  raises : p.raises = false → ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields),
    (c.prog real x).NoRaise
  kinds : ∀ c ∈ p.cases, ∀ (real : Type) [SailReal real] (x : p.Fields),
    (c.prog real x).Raises p.raiseKinds
  invisible : ∀ i ∈ p.invisible, i ∈ p.choices

end
end IsaWitness.Std.RegistryV2
