/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.ScopedProof
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Release

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open Sail ArmFull IsaWitness.Std.Cycle.Proof

/-- Closed release on the domain of V1 and stage-one SVE classifier hits.
The only excluded key is FSQRT. No terminal behavior is inferred for misses.
Classifier queries are independent of machine-state reachability. -/
theorem scoped_release :
    Release scopedDecoder scopedRetry (scopedInventory fullInventory bundle)
      (localPolicy
      (join pinnedGroup (fun _ w => PartTakenCensusOK2
        (fun {α : Type} (u : State) (c : Call α) =>
          NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) w) Sve.census)
      (join pinnedGroup (fun _ w => ∀ (real : Type) [SailReal real] [SailReal.Laws real]
        (cs : Case w.spec.Fields), cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe)
        Sve.draws)
      (join pinnedGroup (fun _ w => EncProgs w) Sve.encProgs)) :=
  ⟨scoped_partition, scoped_coverage, scoped_realized,
    (fun k e h => pinned_facts k e ((scoped_lookup k).symm.trans h)), scoped_retry⟩

end Bind

end
end IsaWitness.Std.RegistryV2
