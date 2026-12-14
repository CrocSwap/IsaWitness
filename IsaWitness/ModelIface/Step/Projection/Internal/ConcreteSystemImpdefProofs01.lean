/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefSource
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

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

#replay_table system_write [
  (ArmFull.Functions.SystemImpdefParts.part4Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 48, 10, 5, 10, 5, 10, 48, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part5Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 48, 8, 6,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 9, 11, 10, 10, 5, 5, 9, 9]),
  (ArmFull.Functions.SystemImpdefParts.part6Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part7Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 48,
      10, 48, 10, 57, 43, 5, 8, 6, 10, 49, 8, 6, 10, 49, 8, 6, 10, 49, 8, 6, 10, 49, 8, 6, 10,
      49, 8, 6, 10, 10, 49, 11, 49, 7, 8, 6, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9,
      11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11,
      10, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9])]


theorem part4Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part4 tail) := by
  rw [part4Source]
  system_write_replay

theorem part5Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part5 tail) := by
  rw [part5Source]
  system_write_replay

theorem part6Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part6 tail) := by
  rw [part6Source]
  system_write_replay

theorem part7Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part7 tail) := by
  rw [part7Source]
  system_write_replay

end
end ArmFull.Functions.SystemImpdefParts
