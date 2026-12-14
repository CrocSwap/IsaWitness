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

theorem part0Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part0 tail) := by
  rw [part0Source]
  systemWriteStep

theorem part1Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part1 tail) := by
  rw [part1Source]
  systemWriteStep

theorem part2Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part2 tail) := by
  rw [part2Source]
  systemWriteStep

theorem part3Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part3 tail) := by
  rw [part3Source]
  systemWriteStep

end
end ArmFull.Functions.SystemImpdefParts
