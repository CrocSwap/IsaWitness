/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.ReadyRank
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Selected

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.RegistryV2.Bind
namespace Bridge

/-- The enabled classifier payload selects its own source rank at the actual
entry state. The handler from that choice runs with exactly the Sail result.
The program case and operands in WordResult are uniform in the carrier. -/
theorem selected_run_with_rank (x : Classified) {k : Key model} {s : State}
    (source : scopedDecoder.source x (some k)) (allowed : k ≠ omitted)
    (ready : ∀ e, lookup (scopedInventory fullInventory bundle) k = some e →
      Ready e.descriptor s) :
    ∃ e, lookup (scopedInventory fullInventory bundle) k = some e ∧
      WordResult e x.query.word s ∧ Effects e.program ∧
      ∀ (real : Type) [SailReal real], ∃ action : SailM Unit,
        choose real x.query.word (Register.SEE.get s.regs) (select x.query.word) =
          some (e.descriptor.seeIndex, action) ∧
        ∀ pc : Int, ArmFull.Functions.__DecodeA64 (real := real) pc x.query.word s =
          action s := by
  obtain ⟨e, row, result, effects⟩ := selected_run x source allowed ready
  refine ⟨e, row, result, effects, ?_⟩
  intro real inst
  have hit := (scoped_partition.exactPath x _).mp source
  have eq := ready_rank (q := x.query) hit ((scoped_lookup k).symm.trans row) (ready e row) real
  obtain ⟨⟨r, action⟩, ha, hr⟩ := Option.map_eq_some_iff.mp eq
  change r = e.descriptor.seeIndex at hr
  subst r
  refine ⟨action, ha, ?_⟩
  intro pc
  rw [selected, ha]
  rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
