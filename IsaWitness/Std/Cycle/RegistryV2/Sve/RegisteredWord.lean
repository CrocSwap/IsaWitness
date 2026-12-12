/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Assembly
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Run

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

theorem run_registered (q : Query) {s : State}
    (ready : ∀ t ∈ patterns, t.active q.word q.floor → Ready t.descriptor s) :
    ∃ k, (decoder Empty).select q = some k ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e q.word s ∧ Effects e.program ∧
        census k e ∧ draws k e ∧ encProgs k e :=
  run_query (base := fun _ => none) (p := bundle) (R := Empty)
    (census := census) (draws := draws) (encProgs := encProgs) inventory_facts q ready

end Sve

end
end IsaWitness.Std.RegistryV2
