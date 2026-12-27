/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.CensusCycle
public import IsaWitness.Release.Export.SingleFaultOrder
public import IsaWitness.Release.Export.SimdSingleFault
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (FaultOrder)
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
open IsaWitness.Release.Export.SingleFaultOrder IsaWitness.Release.Export.SimdSingleFault
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

def singleTable : List Form :=
  formsRegLoadStore ++ formsImmediate ++ formsSimdSingle

theorem singleKinds : ∀ f ∈ singleTable,
    ((fullInventory f).map fun w => w.effects.calls.all (memoryKinds.contains ·)) = some true := by
  decide +kernel

theorem singleOrders {op : Form} {wit : FormWitness op}
    (h : op ∈ singleTable) (canon : fullInventory op = some wit) :
    ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  simp only [singleTable, List.mem_append] at h
  rcases h with (reg | imm) | simd
  · exact (checkedSingleFaultOrder _ reg _ canon).2
  · exact (checkedImmediate _ imm _ canon).2
  · exact (checkedSimdSingleFault _ simd _ canon).2

end IsaWitness.Release.Export.Faults
