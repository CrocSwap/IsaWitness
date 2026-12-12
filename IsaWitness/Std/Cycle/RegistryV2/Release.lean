/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Realized
public import IsaWitness.Std.Cycle.RegistryV2.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Coverage
public import IsaWitness.Std.Cycle.RegistryV2.ClassFacts
public import IsaWitness.Std.Cycle.RegistryV2.Census
public import IsaWitness.Std.Cycle.RegistryV2.RetryWitnessed

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

/-- Evidence for a particular decoder domain, policy and snapshot. The type X
determines the scope. Local inventory proofs alone do not inhabit this card. -/
structure Release {X K R : Type} {P : K → Type u} (d : Decoder X K R)
    (a : Retry (X := X) P) (s : Snapshot P R) (policy : Policy P) : Prop where
  partition : DecoderPartitionSound d
  coverage : Coverage d s
  realized : Realized d s
  facts : Census s (ClassFacts policy)
  retry : RetryWitnessed d a s

end
end IsaWitness.Std.RegistryV2
