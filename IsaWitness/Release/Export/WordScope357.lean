/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Forms.Export.EsbFormOk
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357.Kinds
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.Release.Export.InstructionFacts.FormsStepAll
public import IsaWitness.ModelIface.Core.Export.MemCallAcc

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Instruction.Translation.Scope357
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace IsaWitness.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

open IsaWitness.Std.SummaryPhase0

abbrev quiet : Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

theorem forms : IsaWitness.Forms.Open @CensusEncQV2 quiet where
  step := IsaWitness.Release.FormsStepAll.formsStep_all
  callArgs_ok := by
    haveI := IsaWitness.ModelIface.Core.Export.memCallAccFacts
    exact IsaWitness.Forms.Export.CallArgs.callArgs_ok
  viewQuiet_ok := IsaWitness.Forms.Export.ViewQuiet.viewQuiet_ok

end IsaWitness.Memory.Translation.Scope357
