/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FaultCasesFacts
public import IsaWitness.Release.Export.CheckedAddSub
public import IsaWitness.Release.Export.CheckedLogic
public import IsaWitness.Release.Export.CheckedInteger

/-! # User L2 (M9) Integer projection cases and the residual obligation. -/
open IsaWitness.Release.Export.Faults (CheckedFaults DirectEntryProjection ErrorCallQ FaultCase simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry

namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false

def integerForms : List Form := formsAddSub ++ formsLogic ++ formsInteger

theorem checkedIntegerForms : CheckedFaults integerForms :=
  (checkedAddSub.append checkedLogic).append checkedInteger

variable {inv : InventoryWitnesses}
variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]
theorem integerCases [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (H : S3HypFullG fullInventory inv s c acc)
    (entry : DirectEntryProjection)
    (simple : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs → d.form ∈ integerForms →
      ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds sX @PartTakenTerm)
    (rest : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs → d.form ∉ integerForms →
      ErrorCase real r d cs ∨ FaultCase real sX r d cs) : OtherFormRegs real inv s := by
  apply otherFormRegs_of_faultCases H entry
  intro f x drawn w r d cs reach form
  by_cases mem : d.form ∈ integerForms
  · exact Or.inr (checkedIntegerForms.faultCase H reach form mem
      (simple f x drawn w r d cs reach form mem))
  · exact rest f x drawn w r d cs reach form mem

end IsaWitness.Release.Export.Faults
