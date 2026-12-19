/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkStageOneFrame
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

/-! Walk-snapshot frame for the translate leaf `AArch64_S1Walk` (one frame per file, G7). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot"

theorem S1WF.ArmFull.Functions.AArch64_S1Walk
    (a0 : FaultRecord) (a1 : S1TTWParams) (a2 : BitVec 64) (a3 : Regime) (a4 : AccessDescriptor)
    (a5 : Nat) :
    Preserves walkSnapshot (AArch64_S1Walk a0 a1 a2 a3 a4 a5) :=
  (walkKeep_iff _).1 (WalkKeepAuto.ArmFull.Functions.AArch64_S1Walk a0 a1 a2 a3 a4 a5)

end
