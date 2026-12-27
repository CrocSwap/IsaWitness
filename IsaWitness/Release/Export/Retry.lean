/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Release.Export.Proof.Effects.RetryNoDataV3
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.ModelIface.Core.Export.MemCallAcc

/-! # SEE retry traces -/

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
namespace IsaWitness.Release.Export.Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- No primitive call has contributed a data event when execution raises SEE. -/
theorem seeRaised_events {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG fullInventory inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    r.events = x.events :=
  IsaWitness.Release.Export.Proof.Effects.seeRaised_events fullInstance
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (canonSeeClean_of_fullData fullInstance rfl) H (d := d) hc hrun see

end IsaWitness.Release.Export.Retry
