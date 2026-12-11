/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkPost
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk.CacheOps
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option Elab.async false
source_projection_frame securityRegs : fun (label : ChoiceLabel) => undefined_SecurityState label () using SystemPhase.regsOf
source_no_user securityNoUser : fun (label : ChoiceLabel) => undefined_SecurityState label ()
end IsaWitness.Std.UserView.Decode.CacheWalk.CacheOps
end
