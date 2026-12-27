/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ClassCycleDefs
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.Release.Export.ActualFetch
public import IsaWitness.Release.Export.ActualRetry
public import IsaWitness.Release.Export.OtherActualDefs
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.StaticCycle
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Cycle.Export.S3V2
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.HostReceipt
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BTypeWriteProjection
public import IsaWitness.Cycle.Export.UserExceptionProjections
public import IsaWitness.Release.Export.Proof.Syndrome.SvcFlatRead
import IsaWitness.Cycle.Export.S7
import IsaWitness.Cycle.Export.UserReadMap
import IsaWitness.Forms.Export
import IsaWitness.Forms.Export.CallArgs
import IsaWitness.Forms.Export.ViewQuiet
import IsaWitness.ModelIface.Core.Export.MemCallAcc
import IsaWitness.Release.Export.InstructionFacts.FormsStepAll
import IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.Scope357.Kinds
import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases
import IsaWitness.Release.Export.Memory.Translation.Scope357.Immediate
import IsaWitness.Release.Export.WordScope357
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

end IsaWitness.Release.Export.Faults
