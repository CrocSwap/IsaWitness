/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEventsBase
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEvents.__UNKNOWN_bits
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleWalkEvents.CreateAccDescS1TTW

/-!
# Event frames for the register-only part of the STXR failure path (Lane CO, O-StxrFail)

Each function the `MemOp_STORE` path of `execute_aarch64_instrs_memory_exclusive_single` runs
outside the monitor check and its `then` branch leaves the event log unchanged
(`Preserves eventsObs`), from every state and for every result.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem assert_events (b : Bool) (msg : String) :
    Preserves eventsObs (ArmFull.assert b msg) := by
  intro s
  unfold ArmFull.assert PreSail.assert
  split <;> rfl


set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.X_read :
  (fun (a0 : Int) (a1 : Nat) => X_read a0 a1) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.X_set :
  (fun (a0 : Int) (a1 : Nat) (a2 : BitVec a1) => X_set a0 a1 a2) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.SP_read :
  (fun (a0 : Unit) => SP_read a0) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.CreateAccDescExLDST :
  (fun (a0 : MemOp) (a1 a2 : Bool) => CreateAccDescExLDST a0 a1 a2) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.BigEndian :
  (fun (a0 : AccessType) => BigEndian a0) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.SPESetDataVirtualAddress :
  (fun (a0 : BitVec 64) => SPESetDataVirtualAddress a0) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.CheckSPAlignment :
  (fun (a0 : Unit) => CheckSPAlignment a0) using eventsObs

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Leak.occLabel_events" in
source_projection_frame WalkEvents.ArmFull.Functions.SPESampleExtendedLoadStore :
  (fun (a0 a1 a2 : BitVec 1) (a3 : Bool) => SPESampleExtendedLoadStore a0 a1 a2 a3) using eventsObs

end IsaWitness.Std.Leak
end
