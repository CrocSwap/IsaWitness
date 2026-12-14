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
  (ArmFull.Functions.SystemImpdefParts.part10Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 10, 49, 11, 10, 5, 7, 7, 8, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part11Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part8Agreement,
    #[10, 49, 8, 6, 10, 49, 8, 6, 10, 57, 43, 5, 8, 6, 10, 57, 43, 5, 8, 6, 10, 49, 8, 6, 10, 49,
      8, 6, 10, 49, 8, 6, 10, 48, 8, 6, 10, 10, 57, 43, 5, 11, 50, 7, 8, 6, 10, 57, 43, 5, 8, 6,
      10, 57, 43, 5, 8, 6, 10, 5, 10, 5, 10, 57, 43, 5, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 57,
      43, 5, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 57, 43, 5, 8, 6, 10, 5, 10, 5,
      9, 11, 10, 10, 5, 10, 5, 10, 10, 50, 10, 7, 11, 50, 7, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 6, 10, 50, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 48, 11, 10, 5, 5, 10, 48, 11, 10, 5, 5, 10, 50, 11, 10, 5, 5, 10,
      5, 5, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5,
      9, 9, 11, 10, 5, 9, 9, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 50, 8, 6, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 5, 11, 10, 10, 5, 5, 9, 9, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 10, 50,
      10, 7, 11, 10, 5, 7, 7, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 49, 8, 6, 10, 49, 8, 6, 10, 49, 8, 6, 10,
      49, 8, 6, 10, 48, 11, 10, 48, 8, 6, 10, 5, 10, 5, 10, 5, 5, 11, 10, 10, 5, 5, 9, 9, 7, 11,
      10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9,
      11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 5, 5, 9, 9, 9, 11, 10, 10, 49, 8, 6, 10, 49, 8, 6, 10,
      49, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 5, 11, 10, 10, 5, 5, 9, 10, 10, 5, 5, 9, 11, 10, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 5, 9, 9, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 11, 10, 5, 5, 7, 9, 9, 11, 10, 10, 5, 8,
      6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 6, 10, 5, 10,
      5, 10, 5, 10, 10, 5, 10, 7, 11, 7, 10, 5, 8, 10, 7, 11, 10, 5, 7, 7, 10, 58, 10, 5, 8, 6,
      10, 5, 11, 10, 5, 5, 7, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9,
      9, 11, 10, 10, 5, 10, 5, 10, 5, 5, 9, 10, 10, 5, 5, 9, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5,
      5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 50, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 48, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 11, 10, 10, 5, 10, 5, 10,
      5, 5, 9, 10, 10, 5, 10, 5, 10, 5, 5, 9, 11, 10, 10, 5, 10, 5, 10, 5, 5, 9, 10, 10, 5, 10,
      5, 10, 5, 5, 9, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9]),
  (ArmFull.Functions.SystemImpdefParts.part9Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 49, 8, 6,
      10, 57, 43, 5, 8, 6, 10, 49, 8, 6, 10, 57, 43, 5, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 50, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 10, 50, 10, 7, 11, 10, 5, 7, 7, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 5, 5, 9, 11, 10, 10,
      5, 5, 9, 9, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10,
      10, 49, 11, 10, 5, 10, 5, 10, 5, 10, 5, 5, 7, 9, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 5, 9, 9])]


theorem part8Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part8 tail) := by
  rw [part8Source]
  system_write_replay

theorem part9Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part9 tail) := by
  rw [part9Source]
  system_write_replay

theorem part10Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part10 tail) := by
  rw [part10Source]
  system_write_replay

theorem part11Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part11 tail) := by
  rw [part11Source]
  system_write_replay

end
end ArmFull.Functions.SystemImpdefParts
