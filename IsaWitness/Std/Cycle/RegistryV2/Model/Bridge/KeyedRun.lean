/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.EntryName
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SelectedRun

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.RegistryV2.Bind
namespace Bridge

/-- At the actual entry SEE, the selected decoder name is precisely the
scoped classifier key. The same handler witnesses the complete Sail result. -/
theorem keyed_run (x : Classified) {k : Key model} {s : State}
    (source : scopedDecoder.source x (some k)) (allowed : k ≠ omitted)
    (ready : ∀ e, lookup (scopedInventory fullInventory bundle) k = some e →
      Ready e.descriptor s) :
    ∃ e, lookup (scopedInventory fullInventory bundle) k = some e ∧
      WordResult e x.query.word s ∧ Effects e.program ∧
      ∀ (real : Type) [SailReal real], ∃ action : SailM Unit,
        choose real x.query.word (Register.SEE.get s.regs) (select x.query.word) =
          some (e.descriptor.seeIndex, action) ∧
        nameAt e.descriptor.seeIndex = some k ∧
        ∀ pc : Int, ArmFull.Functions.__DecodeA64 (real := real) pc x.query.word s =
          action s := by
  obtain ⟨e, row, result, effects, handlers⟩ := selected_run_with_rank x source allowed ready
  refine ⟨e, row, result, effects, ?_⟩
  intro real inst
  obtain ⟨action, ha, outcome⟩ := handlers real
  exact ⟨action, ha, entry_name ((scoped_lookup k).symm.trans row), outcome⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
