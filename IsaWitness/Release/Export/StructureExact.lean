/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.StructureCase
public import IsaWitness.Release.Export.Memory.Lanes.StoreTable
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

open IsaWitness.Release.Export.Faults (nonDirect)
open IsaWitness.Release.Export.Proof.Effects (TakenRegs)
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
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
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

open IsaWitness.Forms.Impl.Forms

theorem structureStoreKinds : ∀ op ∈ IsaWitness.Release.Export.Memory.Lanes.StoreOrder.stores,
    ((fullInventory op).map fun wit =>
      (nonDirect wit.effects.calls).all (memoryKinds.contains ·)) = some true := by
  decide +kernel

private theorem oneData {op : Form} (data : FormData op)
    (eq : fullInstance.data op = some data)
    (one : ∀ y, (structureTargets (data.encode y)).length = 1) :
    ∀ wit : FormWitness op, fullInventory op = some wit →
      ∀ y, (structureTargets (wit.spec.encode y)).length = 1 := by
  intro wit hw
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    cases Option.some.inj hw
    exact one
  · contradiction

def oneLoadForms : List Form :=
  [SimdStructure.Ld1Lane.form, SimdStructure.Ld1LanePost.form,
   SimdStructure.Ld1Replicate.form, SimdStructure.Ld1ReplicatePost.form]

theorem oneLength {op : Form} (h : op ∈ oneLoadForms) :
    ∀ wit : FormWitness op, fullInventory op = some wit →
      ∀ y, (structureTargets (wit.spec.encode y)).length = 1 := by
  simp only [oneLoadForms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · apply oneData SimdStructure.Ld1Lane.data rfl
    intro y
    change (structureTargets (SimdStructure.Ld1Lane.encode y)).length = 1
    exact (congrArg List.length (ld1Lane_schedule y)).trans (laneTargets_length _ _)
  · apply oneData SimdStructure.Ld1LanePost.data rfl
    intro y
    change (structureTargets (SimdStructure.Ld1LanePost.encode y)).length = 1
    exact (congrArg List.length (ld1LanePost_schedule y)).trans (laneTargets_length _ _)
  · apply oneData SimdStructure.Ld1Replicate.data rfl
    intro y
    change (structureTargets (SimdStructure.Ld1Replicate.encode y)).length = 1
    exact (congrArg List.length (ld1Replicate_schedule y)).trans (laneTargets_length _ _)
  · apply oneData SimdStructure.Ld1ReplicatePost.data rfl
    intro y
    change (structureTargets (SimdStructure.Ld1ReplicatePost.encode y)).length = 1
    exact (congrArg List.length (ld1ReplicatePost_schedule y)).trans (laneTargets_length _ _)

end IsaWitness.Release.Export.Memory.Lanes
