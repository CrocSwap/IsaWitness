/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.RegistryV2.Policy
public import IsaWitness.Std.Cycle.RegistryV2.Region
public import IsaWitness.Std.Cycle.RegistryV2.Effects
public import IsaWitness.Std.Cycle.RegistryV2.Step

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- The caller fixes the census, draw and call-encoding obligations. The region,
effect and full-result obligations are fixed by the registry. -/
def localPolicy {model : String}
    (census draws encProgs : (k : Key model) → Entry k → Prop) :
    Policy (fun k : Key model => Entry k) :=
  ⟨fun _ e => Region e.program, fun _ e => Effects e.program,
    fun _ e => Step e.program, census, draws, encProgs⟩

end
end IsaWitness.Std.RegistryV2
