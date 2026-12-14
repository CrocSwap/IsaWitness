/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefSource
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

namespace ArmFull.Functions.SystemImpdefParts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 2200000
set_option maxRecDepth 40000
public section

theorem part4Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part4 tail) := by
  rw [part4Source]
  systemWriteStep

theorem part5Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part5 tail) := by
  rw [part5Source]
  systemWriteStep

theorem part6Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part6 tail) := by
  rw [part6Source]
  systemWriteStep

theorem part7Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part7 tail) := by
  rw [part7Source]
  systemWriteStep

end
end ArmFull.Functions.SystemImpdefParts
