/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Retry
public import IsaWitness.Std.Release.Premises.RetryInventory

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

open ArmFull IsaWitness.Std.Cycle.Proof

/-- Specialize the registry certificate after translation and the descriptor update.
Only successful classifier pairs need a row. No-target outcomes remain separate. -/
theorem witnessedRetry_registry_full (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) :
    WitnessedRetry fullInventory s c acc :=
  witnessedRetry_of_inventory RegistryV2.Bind.retryInventory_full s c acc

end
end IsaWitness.Std.Release
