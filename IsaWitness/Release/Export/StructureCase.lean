/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.StructurePrefix
public import IsaWitness.Release.Export.VectorCycle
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
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults
namespace IsaWitness.Release.Export.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Std.SummaryPhase0
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

end IsaWitness.Release.Export.Memory.Lanes
