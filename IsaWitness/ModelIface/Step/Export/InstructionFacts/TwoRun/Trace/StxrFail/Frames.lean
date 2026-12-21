/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0118
public import ArmFull.Fn.M0144
public import ArmFull.Fn.M0146
public import ArmFull.Fn.M0204
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M0236
public import ArmFull.Fn.M0255
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.CycleWalkEventsBase.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.StxrFail.Frames

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.StxrFail.Frames
set_option autoImplicit false

theorem BigEndian :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : ArmFull.AccessType),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.BigEndian a0) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.BigEndian

theorem CheckSPAlignment :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : Unit),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.CheckSPAlignment a0) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.CheckSPAlignment

theorem CreateAccDescExLDST :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : ArmFull.MemOp) (a1 a2 : Bool),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.CreateAccDescExLDST a0 a1 a2) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.CreateAccDescExLDST

theorem SPESetDataVirtualAddress :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : BitVec (64 : Nat)),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.SPESetDataVirtualAddress a0) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.SPESetDataVirtualAddress

theorem SP_read :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : Unit),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.SP_read a0) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.SP_read

theorem X_read :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : Int) (a1 : Nat),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.X_read a0 a1) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.X_read

theorem X_set :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (a0 : Int) (a1 : Nat) (a2 : BitVec a1),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.Functions.X_set a0 a1 a2) :=
  @_root_.IsaWitness.Std.Leak.WalkEvents.ArmFull.Functions.X_set

theorem assert_events :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (b : Bool) (msg : String),
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves IsaWitness.Std.Leak.eventsObs
        (ArmFull.assert b msg) :=
  @_root_.IsaWitness.Std.Leak.assert_events

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.StxrFail.Frames
