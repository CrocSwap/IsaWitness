/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PinnedGroup
public import IsaWitness.Std.Cycle.RegistryV2.Bind.KeyInjective
public import IsaWitness.Std.Cycle.RegistryV2.Bind.BothFull
public import IsaWitness.Std.Cycle.RegistryV2.Bind.BothRetry

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open Sail ArmFull IsaWitness.Std.Cycle.Proof

/-- All local facts for the combined inventory. No supplied injectivity proof. -/
theorem pinned_facts :
    Census (both pinnedGroup fullInventory bundle) (ClassFacts (localPolicy
      (join pinnedGroup (fun _ w => PartTakenCensusOK2
        (fun {α : Type} (u : State) (c : Call α) =>
          NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) w) Sve.census)
      (join pinnedGroup (fun _ w => ∀ (real : Type) [SailReal real] [SailReal.Laws real]
        (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe)
        Sve.draws)
      (join pinnedGroup (fun _ w => EncProgs w) Sve.encProgs))) :=
  both_full (legacyKey_injective pinnedGroup)

/-- Every classified pair has an enabled source and target with the exact
projected programs. Includes pairs whose first program never raises SEE. -/
theorem pinned_pair {x y : RetryQuery} {k j : Key model}
    (edge : (keyedRetry pinnedGroup true (agreement pinnedGroup)).edge x k y j)
    (hx : (keyedDecoder Empty pinnedGroup true).select x = some k)
    (hy : (keyedDecoder Empty pinnedGroup true).select y = some j) :
    ∃ e t, lookup (both pinnedGroup fullInventory bundle) k = some e ∧
      lookup (both pinnedGroup fullInventory bundle) j = some t ∧
      agreement pinnedGroup x k e y j t :=
  both_pair (legacyKey_injective pinnedGroup) bundle edge hx hy

theorem pinned_retry :
    RetryWitnessed (keyedDecoder Empty pinnedGroup true)
      (keyedRetry pinnedGroup true (agreement pinnedGroup))
      (both pinnedGroup fullInventory bundle) :=
  both_retry (legacyKey_injective pinnedGroup) bundle

end Bind

end
end IsaWitness.Std.RegistryV2
