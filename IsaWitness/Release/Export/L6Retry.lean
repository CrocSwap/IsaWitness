/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.L6Routes
import IsaWitness.Release.S3V2Wiring
public import IsaWitness.Release.FormsStepAll
public import IsaWitness.Release.MissingSysStep
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.ModelIface.Core.Export.MemCallAcc

/-! # L6 L2 (M10) Canonical inventory and SEE retry traces -/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.L6Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

abbrev quiet : Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

theorem formsOpen : IsaWitness.Forms.Open @CensusEncQV2 quiet where
  step := IsaWitness.Release.FormsStepAll.formsStep_all
  callArgs_ok := by
    haveI := IsaWitness.ModelIface.Core.Export.memCallAccFacts
    exact IsaWitness.Forms.Export.CallArgs.callArgs_ok
  viewQuiet_ok := IsaWitness.Forms.Export.ViewQuiet.viewQuiet_ok

/-- The full table including the system forms, using the same witnesses as the L1 card. -/
def fullInstance : IsaWitness.Forms.Api.Instance @CensusEncQV2 quiet :=
  haveI := missingSysStep_inst
  haveI := formsOpen
  IsaWitness.Forms.Export.Inventory.fullInstance
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet)) rfl

abbrev fullInventory : InventoryWitnesses := fullInstance.inventory

/-- No primitive call has contributed a data event when execution raises SEE. -/
theorem seeRaised_events {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG fullInventory inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    r.events = x.events :=
  IsaWitness.Cycle.Export.L6Routes.seeRaised_events fullInstance
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (canonSeeClean_of_fullData fullInstance rfl) H (d := d) hc hrun see

end IsaWitness.Release.Export.L6Retry
