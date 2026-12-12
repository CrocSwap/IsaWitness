/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.BothFacts
public import IsaWitness.Std.Cycle.RegistryV2.Bind.CensusV2
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Assembly
public import IsaWitness.Std.Cycle.Proof.S3CensusEncInventory

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open Sail ArmFull IsaWitness.Std.Cycle.Proof

/-- The legacy encoding projection, used alongside the V2 census and draws. -/
theorem legacy_encoding : Census (Inv.snapshot fullInventory) (fun _ w => EncProgs w) := by
  intro f w hit
  rw [lookup_snapshot] at hit
  exact encProgs_inventory f w hit

/-- The full legacy inventory and all eight additions, retaining the two
distinct call and carrier policies. No coverage of missing entries is inferred. -/
theorem both_full {group : Form → String} (inj : Function.Injective (legacyKey group)) :
    Census (both group fullInventory bundle) (ClassFacts (localPolicy
      (join group (fun _ w => PartTakenCensusOK2
        (fun {α : Type} (u : State) (c : Call α) =>
          NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) w) Sve.census)
      (join group (fun _ w => ∀ (real : Type) [SailReal real] [SailReal.Laws real]
        (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe)
        Sve.draws)
      (join group (fun _ w => EncProgs w) Sve.encProgs))) :=
  both_facts (group := group) (inv := fullInventory) (p := bundle) inj
    censusV2_full drawsV2_full legacy_encoding inventory_facts

end Bind

end
end IsaWitness.Std.RegistryV2
