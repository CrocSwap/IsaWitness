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
  (ArmFull.Functions.SystemImpdefParts.part16Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part17Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part18Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 9]),
  (ArmFull.Functions.SystemImpdefParts.part19Agreement,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 48,
      8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5,
      10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 10, 5, 10, 48, 8, 10, 5, 9])]


theorem part16Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part16 tail) := by
  rw [part16Source]
  system_write_replay

theorem part17Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part17 tail) := by
  rw [part17Source]
  system_write_replay

theorem part18Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part18 tail) := by
  rw [part18Source]
  system_write_replay

theorem part19Agreement (tail : SailM Unit) (ht : InScope tail) : InScope (part19 tail) := by
  rw [part19Source]
  system_write_replay

end
end ArmFull.Functions.SystemImpdefParts
