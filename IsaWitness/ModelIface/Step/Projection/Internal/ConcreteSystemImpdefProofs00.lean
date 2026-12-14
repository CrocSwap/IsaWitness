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
  (ArmFull.Functions.SystemImpdefParts.part0Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 8, 10, 8, 10, 42, 10, 58, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 7, 8, 7, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      9]),
  (ArmFull.Functions.SystemImpdefParts.part1Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part2Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part3Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 49, 8, 6, 10, 49, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9,
      11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 10, 10, 5, 5, 9])]


theorem part0Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part0 tail) := by
  rw [part0Source]
  system_write_replay

theorem part1Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part1 tail) := by
  rw [part1Source]
  system_write_replay

theorem part2Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part2 tail) := by
  rw [part2Source]
  system_write_replay

theorem part3Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part3 tail) := by
  rw [part3Source]
  system_write_replay

end
end ArmFull.Functions.SystemImpdefParts
