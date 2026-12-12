/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.NoAbove
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Realized
public import IsaWitness.Std.Cycle.RegistryV2.Release

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

/-- A release for the eight-pattern query domain. It requires the actual
per-entry certificates. No outside-word or terminal coverage is implied. -/
theorem card {R : Type} {p : Programs} {policy : Policy (fun k : Key model => Entry k)}
    (facts : Census (install (fun _ => none : Snapshot (fun k : Key model => Entry k) R) p)
      (ClassFacts policy)) :
    Release (decoder R) reentry (install (fun _ => none) p) policy :=
  ⟨partition, coverage p, realized p, facts, standalone_retry _⟩

end Sve

end
end IsaWitness.Std.RegistryV2
