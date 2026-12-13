/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkRegime
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkDebugQuery
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkQueries
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemPhaseFrame
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option Elab.async false

source_projection_frame startInfo_regs : fun (regime : Regime) (ss : SecurityState)
    (acc : AccessDescriptor)
  (va : BitVec 64) (n : Int) => AArch64_GetTranslationStartInfo regime ss acc va n
      using SystemPhase.regsOf
source_no_user startInfo_clean : fun (regime : Regime) (ss : SecurityState) (acc : AccessDescriptor)
  (va : BitVec 64) (n : Int) => AArch64_GetTranslationStartInfo regime ss acc va n


end IsaWitness.Std.UserView.Decode.CacheWalk
end
