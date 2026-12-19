/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.S3V2Wiring
public import IsaWitness.Release.Export.FormQuiet
import IsaWitness.Release.Export.FormOpen
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.MissingSysStep

public section
namespace IsaWitness.Release.Export.InstructionFacts
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory
set_option autoImplicit false

export _root_.IsaWitness.Release (canonSeeClean_of_fullData esbFormOk_of_fullData
  s3V2Facts_of_remaining s3V2Leaves_of_remaining)

/-- Both form projections use the complete inventory constructed for S3. -/
theorem fullTable : ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
    (I : IsaWitness.Forms.Api.Instance Q V),
    I.data = IsaWitness.Forms.Table.SeeCleanData.fullData := by
  haveI := missingSysStep_inst
  haveI := formsOpen
  exact ⟨@CensusEncQV2, quiet, IsaWitness.Forms.Export.Inventory.fullInstance
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl, rfl⟩

/-- Joint inventory equality and closed step facts for the actual census predicate. -/
theorem fullTableSteps : ∃ (I : IsaWitness.Forms.Api.Instance @CensusEncQV2 quiet),
    I.data = IsaWitness.Forms.Table.SeeCleanData.fullData ∧
      IsaWitness.ModelIface.Step.StepFacts := by
  haveI := missingSysStep_inst
  haveI := formsOpen
  exact ⟨IsaWitness.Forms.Export.Inventory.fullInstance
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl, rfl,
    SveV1.stepSupplier⟩

end IsaWitness.Release.Export.InstructionFacts
