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
  (ArmFull.Functions.SystemImpdefParts.part20Agreement,
    #[10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48,
      8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5,
      10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part21Agreement,
    #[10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48,
      8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5,
      10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part22Agreement,
    #[10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48,
      8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 57, 43, 5, 11, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 48, 8, 6, 10, 50, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 10, 48, 11, 7, 48, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      48, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 50, 8,
      6, 10, 50, 8, 6, 10, 48, 8, 6, 10, 50, 8, 6, 10, 50, 8, 6, 10, 5, 10, 5, 10, 48, 8, 6, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 11, 7,
      10, 5, 7, 10, 5, 10, 5, 10, 5, 10, 11, 7, 10, 5, 7, 5, 11, 10, 10, 5, 10, 5, 10, 5, 5, 9,
      9, 11, 10, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10,
      5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10,
      10, 5, 10, 5, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 11, 10, 10, 5, 5, 9, 9, 7])]


theorem part20Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part20 tail) := by
  rw [part20Source]
  system_write_replay

theorem part21Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part21 tail) := by
  rw [part21Source]
  system_write_replay

theorem part22Agreement : InScope (part22) := by
  rw [part22Source]
  system_write_replay

end
end ArmFull.Functions.SystemImpdefParts
