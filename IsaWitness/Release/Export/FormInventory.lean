/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormOpen

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- The full table including the system forms, using the same witnesses as the L1 card. -/
def fullInstance : IsaWitness.Forms.Api.Instance @CensusEncQV2 quiet :=
  haveI := missingSysStep_inst
  haveI := formsOpen
  IsaWitness.Forms.Export.Inventory.fullInstance
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl

abbrev fullInventory : InventoryWitnesses := fullInstance.inventory

end IsaWitness.Release.Export.FormInventory
